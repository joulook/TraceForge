//! `export --stream`: the export's lines spilled to disk as they are produced,
//! instead of the whole summary index held in memory until the end.
//!
//! **Deduplication.** A line is kept once, by a 128-bit hash of its bytes (two
//! fixed-key SipHash-1-3 passes, as `Sig::hash128`); only the hash and the
//! line's signature-shape hash are held per distinct line. A line met again
//! with another shape hash refuses with `Collision`, as the partitioned export
//! does (`export_p.rs`, X1): unlike the sequential index, two unequal summaries
//! of one shape that render alike are not refused, since no values are kept.
//! Two distinct lines with one 128-bit hash would lose the second line; the
//! probability is about n²/2¹²⁹ for n lines (below 10⁻²² at n = 10⁸).
//!
//! **Order.** New lines are buffered up to [`CHUNK_BYTES`], sorted bytewise and
//! written to a chunk file in a directory beside the output (`<out>.chunks`);
//! at the end the chunks are merged, at most [`FAN_IN`] at a time (intermediate
//! passes when there are more), into the file, so it has the sequential
//! export's header and its lines in byte order, as before. The directory is
//! removed, best-effort (a removal error is ignored), when the spill is
//! dropped: after the merge, and on every failure. It can stay behind when
//! removing it is not permitted, e.g. if the output's parent became read-only.

use std::cmp::Reverse;
use std::collections::hash_map::{DefaultHasher, Entry};
use std::collections::{BinaryHeap, HashMap};
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};

/// Bytes of new lines buffered before a chunk is sorted and written.
pub(crate) const CHUNK_BYTES: usize = 256 << 20;

/// Chunk files merged at once (the open-file bound of the merge).
pub(crate) const FAN_IN: usize = 64;

/// A line's 128-bit hash.
fn line_hash(line: &str) -> u128 {
    let half = |seed: u8| {
        let mut h = DefaultHasher::new();
        seed.hash(&mut h);
        line.hash(&mut h);
        h.finish() as u128
    };
    (half(0) << 64) | half(1)
}

/// What [`LineSpill::add`] did with a line.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Added {
    New,
    Seen,
    /// The line was met before with another signature-shape hash.
    Collision,
}

pub(crate) struct LineSpill {
    dir: PathBuf,
    seen: HashMap<u128, u128>,
    buf: Vec<String>,
    bytes: usize,
    chunk_bytes: usize,
    chunks: Vec<PathBuf>,
    fan_in: usize,
    /// Test-only: the most bytes buffered before a flush, and the chunks written.
    #[cfg(test)]
    pub(crate) peak_bytes: usize,
    #[cfg(test)]
    pub(crate) chunks_written: usize,
}

impl LineSpill {
    /// A spill whose chunks go to `<out>.chunks` (created empty).
    pub(crate) fn new(out: &Path, chunk_bytes: usize) -> std::io::Result<Self> {
        let mut d = out.as_os_str().to_owned();
        d.push(".chunks");
        let dir = PathBuf::from(d);
        let _ = fs::remove_dir_all(&dir);
        // Not `create_dir_all`: a missing parent of the output is an error, as for the export itself.
        fs::create_dir(&dir)?;
        Ok(LineSpill {
            dir,
            seen: HashMap::new(),
            buf: Vec::new(),
            bytes: 0,
            chunk_bytes,
            chunks: Vec::new(),
            fan_in: FAN_IN,
            #[cfg(test)]
            peak_bytes: 0,
            #[cfg(test)]
            chunks_written: 0,
        })
    }

    /// The merge's fan-in (default [`FAN_IN`]; tests set a small one). At least 2.
    #[cfg(test)]
    pub(crate) fn set_fan_in(&mut self, n: usize) {
        assert!(n >= 2, "line spill: a fan-in of at least 2");
        self.fan_in = n;
    }

    /// Distinct lines so far.
    pub(crate) fn lines(&self) -> usize {
        self.seen.len()
    }

    pub(crate) fn add(&mut self, line: String, shape: u128) -> std::io::Result<Added> {
        match self.seen.entry(line_hash(&line)) {
            Entry::Occupied(o) => Ok(if *o.get() == shape { Added::Seen } else { Added::Collision }),
            Entry::Vacant(v) => {
                v.insert(shape);
                self.bytes += line.len() + 1;
                self.buf.push(line);
                #[cfg(test)]
                {
                    self.peak_bytes = self.peak_bytes.max(self.bytes);
                }
                if self.bytes >= self.chunk_bytes {
                    self.flush()?;
                }
                Ok(Added::New)
            }
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        if self.buf.is_empty() {
            return Ok(());
        }
        self.buf.sort_unstable();
        let p = self.dir.join(format!("{:06}", self.chunks.len()));
        let mut w = BufWriter::new(fs::File::create(&p)?);
        for l in self.buf.drain(..) {
            w.write_all(l.as_bytes())?;
            w.write_all(b"\n")?;
        }
        w.into_inner().map_err(|e| e.into_error())?;
        self.bytes = 0;
        self.chunks.push(p);
        #[cfg(test)]
        {
            self.chunks_written += 1;
        }
        Ok(())
    }

    /// Writes `header` and every distinct line in byte order to `path` (through
    /// `<path>.tmp`, renamed into place). Returns the number of lines written.
    /// The chunk directory is removed when the spill is dropped, here or on any
    /// earlier failure.
    pub(crate) fn finish(mut self, path: &Path, header: &str) -> Result<usize, String> {
        self.flush().map_err(|e| e.to_string()).and_then(|()| self.merge(path, header))
    }

    /// Merges at most `fan_in` chunks at a time: while there are more, groups of `fan_in` are
    /// merged into intermediate chunks (each group's inputs removed once merged), so at most
    /// `fan_in` chunk files and the output are open at once.
    fn merge(&mut self, path: &Path, header: &str) -> Result<usize, String> {
        let mut level = std::mem::take(&mut self.chunks);
        let mut pass = 0usize;
        while level.len() > self.fan_in {
            let mut next = Vec::with_capacity(level.len().div_ceil(self.fan_in));
            for (g, group) in level.chunks(self.fan_in).enumerate() {
                let p = self.dir.join(format!("m{pass:03}-{g:06}"));
                let f = fs::File::create(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                let mut w = BufWriter::new(f);
                merge_files(group, &mut w)?;
                w.into_inner().map_err(|e| format!("{}: {}", p.display(), e.into_error()))?;
                for c in group {
                    let _ = fs::remove_file(c);
                }
                next.push(p);
            }
            level = next;
            pass += 1;
        }
        self.chunks = level;
        let mut tmp = path.as_os_str().to_owned();
        tmp.push(".tmp");
        let tmp = PathBuf::from(tmp);
        let written = (|| -> Result<usize, String> {
            let mut w = BufWriter::new(fs::File::create(&tmp).map_err(|e| e.to_string())?);
            writeln!(w, "{header}").map_err(|e| e.to_string())?;
            let n = merge_files(&self.chunks, &mut w)?;
            w.into_inner().map_err(|e| e.into_error().to_string())?.sync_all().map_err(|e| e.to_string())?;
            fs::rename(&tmp, path).map_err(|e| e.to_string())?;
            Ok(n)
        })();
        if written.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        written.map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// The k-way merge of the sorted files `srcs` into `w`, one line and `\n` each; the number of lines.
fn merge_files<W: Write>(srcs: &[PathBuf], w: &mut W) -> Result<usize, String> {
    let mut readers = Vec::with_capacity(srcs.len());
    for c in srcs {
        readers.push(ChunkLines(BufReader::new(fs::File::open(c).map_err(|e| format!("{}: {e}", c.display()))?)));
    }
    let mut heap = BinaryHeap::new();
    for (i, r) in readers.iter_mut().enumerate() {
        if let Some(l) = r.next() {
            heap.push(Reverse((l.map_err(|e| format!("{}: {e}", srcs[i].display()))?, i)));
        }
    }
    let mut n = 0usize;
    while let Some(Reverse((l, i))) = heap.pop() {
        w.write_all(l.as_bytes()).and_then(|()| w.write_all(b"\n")).map_err(|e| e.to_string())?;
        n += 1;
        if let Some(next) = readers[i].next() {
            heap.push(Reverse((next.map_err(|e| format!("{}: {e}", srcs[i].display()))?, i)));
        }
    }
    Ok(n)
}

/// A chunk's lines with exactly the final `\n` removed (`BufRead::lines` would also drop a `\r`);
/// a last line without its `\n` is an error.
struct ChunkLines(BufReader<fs::File>);

impl Iterator for ChunkLines {
    type Item = std::io::Result<String>;
    fn next(&mut self) -> Option<Self::Item> {
        let mut l = String::new();
        match self.0.read_line(&mut l) {
            Ok(0) => None,
            // Every chunk line was written with its `\n`; a last line without one is a damaged chunk.
            Ok(_) if l.ends_with('\n') => {
                l.pop();
                Some(Ok(l))
            }
            Ok(_) => Some(Err(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "a chunk line without its newline (a truncated chunk)",
            ))),
            Err(e) => Some(Err(e)),
        }
    }
}

impl Drop for LineSpill {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[cfg(test)]
#[path = "line_spill_tests.rs"]
mod line_spill_tests;
