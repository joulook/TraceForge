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
//! export's header and its lines in byte order, as before; the file is
//! gzip-compressed when its path ends in `.gz` (`N2`, `summary_io.rs`).
//!
//! **Compressed chunks (`N2`, option A).** When the output's path ends in `.gz`,
//! every chunk (the first-level chunks and the intermediate merge passes' files)
//! is written gzip-compressed too, at [`CHUNK_GZIP_LEVEL`] (fast: the chunks are
//! read back and re-encoded, so their level never reaches the output's bytes);
//! a plain output keeps plain chunks, as before. [`CHUNK_BYTES`] counts the
//! uncompressed bytes buffered in memory either way. Chunks are read back through
//! `summary_io::open`, so a truncated or corrupt compressed chunk is a read
//! error, never a shorter merge. The merge also refuses a chunk whose kind (gzip
//! or plain, by its first bytes) is not the spill's, and an empty chunk in either
//! mode (a chunk is never written empty), so a chunk emptied or replaced before
//! the merge is an error too.
//!
//! **Chunk lengths.** Each chunk's line count and uncompressed byte count are
//! recorded when it is written (an intermediate file's are its group's sums: the
//! lines are distinct, so a merge drops none), and the merge checks every chunk's
//! counts once it is drained, before the output is renamed into place. So a chunk
//! cut at a line boundary, or one with lines added, is an error, never a shorter
//! or longer output. Not detected: a plain chunk's bytes altered in place without
//! changing its length (a compressed chunk's are, by its CRC-32), and in either
//! mode a chunk rewritten whole, validly encoded and sorted, with the same line
//! and byte counts. The checks guard against loss and truncation, not tampering.
//!
//! **Disk.** At any moment the spill holds every chunk not yet removed (during
//! an intermediate pass: the groups not yet merged, the replacements already
//! written, the current group's inputs and its growing replacement) plus the
//! growing `<out>.tmp`, and an existing output file stays until the final rename.
//! A replacement holds exactly its group's lines and its inputs are removed once
//! it is written, so during a pass the chunks take about one level's size plus
//! the current group's replacement; during the final merge, the last level plus
//! the growing output. The peak is about the chunks' total size plus the larger
//! of one group and the output, plus any existing output: for a `.gz` output, in
//! level-[`CHUNK_GZIP_LEVEL`] and level-6 compressed bytes. The directory is
//! removed, best-effort (a removal error is ignored), when the spill is
//! dropped: after the merge, and on every failure. It can stay behind when
//! removing it is not permitted, e.g. if the output's parent became read-only.

use std::cmp::Reverse;
use std::collections::hash_map::{DefaultHasher, Entry};
use std::collections::{BinaryHeap, HashMap};
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{BufRead, BufWriter, Write};
use std::path::{Path, PathBuf};

use flate2::write::GzEncoder;
use flate2::{Compression, GzBuilder};

use super::summary_io::{self, gz_by_name, SummaryReader, SummaryWriter};

/// Bytes of new lines buffered before a chunk is sorted and written.
pub(crate) const CHUNK_BYTES: usize = 256 << 20;

/// Chunk files merged at once (the open-file bound of the merge).
pub(crate) const FAN_IN: usize = 64;

/// The gzip level of a compressed chunk (only the speed and the chunks' size depend on it).
pub(crate) const CHUNK_GZIP_LEVEL: u32 = 1;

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
    chunks: Vec<Chunk>,
    fan_in: usize,
    /// Chunks are gzip-compressed: the output's path ends in `.gz`.
    gz: bool,
    /// Test-only: the most bytes buffered before a flush, and the chunks written.
    #[cfg(test)]
    pub(crate) peak_bytes: usize,
    #[cfg(test)]
    pub(crate) chunks_written: usize,
}

/// The entries of `dir` when every one is a regular file named as the spill names
/// its files: a chunk (`NNNNNN`), a merge pass's output (`mPPP-NNNNNN`), or either
/// with `.tmp`; `None` otherwise. An empty directory counts.
fn stale_chunks(dir: &Path) -> std::io::Result<Option<Vec<std::ffi::OsString>>> {
    fn digits(s: &str, n: usize) -> bool {
        s.len() == n && s.bytes().all(|b| b.is_ascii_digit())
    }
    let mut names = Vec::new();
    for e in fs::read_dir(dir)? {
        let e = e?;
        if !e.file_type()?.is_file() {
            return Ok(None);
        }
        let name = e.file_name();
        let Some(text) = name.to_str() else {
            return Ok(None);
        };
        let text = text.strip_suffix(".tmp").unwrap_or(text);
        let ok = digits(text, 6)
            || (text.len() == 11
                && text.starts_with('m')
                && text.as_bytes()[4] == b'-'
                && digits(&text[1..4], 3)
                && digits(&text[5..], 6));
        if !ok {
            return Ok(None);
        }
        names.push(name);
    }
    Ok(Some(names))
}

/// The identity of a directory (device and inode), to notice a replaced directory.
#[cfg(unix)]
fn dir_id(m: &fs::Metadata) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    Some((m.dev(), m.ino()))
}
#[cfg(not(unix))]
fn dir_id(_: &fs::Metadata) -> Option<(u64, u64)> {
    None
}

fn not_chunks(dir: &Path) -> std::io::Error {
    std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        format!(
            "{} exists and is not a chunk directory left by an export; remove it",
            dir.display()
        ),
    )
}

fn changed(dir: &Path) -> std::io::Error {
    std::io::Error::other(format!(
        "{} changed while its stale chunks were removed; remove it",
        dir.display()
    ))
}

/// Removes a killed run's `dir` (an entry list from [`stale_chunks`]) by the validated
/// names only: one `remove_file` each (never recursive; a symlink is unlinked, not
/// followed), each after checking that `dir` is still the validated directory and the
/// entry still a regular file; then a non-recursive `remove_dir`, which fails if anything
/// was added meanwhile. A change met on the way refuses the export and leaves the rest in
/// place. The checks are by name and directory identity, not file identity: a process
/// that concurrently replaces a regular file at a validated name, or swaps `dir` for a
/// symlink or another directory between a check and an unlink, is not detected (the
/// user's own path, tampered with during the export; out of scope, as for the chunks
/// themselves).
fn remove_stale(
    dir: &Path,
    names: &[std::ffi::OsString],
    id: Option<(u64, u64)>,
) -> std::io::Result<()> {
    for name in names {
        let m = fs::symlink_metadata(dir)?;
        if !m.is_dir() || dir_id(&m) != id {
            return Err(changed(dir));
        }
        let p = dir.join(name);
        match fs::symlink_metadata(&p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
            Ok(f) if !f.is_file() => return Err(changed(dir)),
            Ok(_) => {}
        }
        match fs::remove_file(&p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            r => r?,
        }
    }
    let m = fs::symlink_metadata(dir)?;
    if !m.is_dir() || dir_id(&m) != id {
        return Err(changed(dir));
    }
    fs::remove_dir(dir).map_err(|_| changed(dir))
}

impl LineSpill {
    /// A spill whose chunks go to `<out>.chunks` (created empty), compressed when `out` ends in `.gz`.
    /// An existing `<out>.chunks` (a killed run's) is removed only when it is a directory that
    /// holds nothing but chunk files (see [`stale_chunks`]), and then entry by entry
    /// ([`remove_stale`]); anything else is refused, since `--stream` is the sequential
    /// export's default and the path is the user's.
    pub(crate) fn new(out: &Path, chunk_bytes: usize) -> std::io::Result<Self> {
        let gz = gz_by_name(out);
        let mut d = out.as_os_str().to_owned();
        d.push(".chunks");
        let dir = PathBuf::from(d);
        match fs::symlink_metadata(&dir) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
            Ok(m) if m.is_dir() => match stale_chunks(&dir)? {
                Some(names) => remove_stale(&dir, &names, dir_id(&m))?,
                None => return Err(not_chunks(&dir)),
            },
            Ok(_) => return Err(not_chunks(&dir)),
        }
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
            gz,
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
            Entry::Occupied(o) => Ok(if *o.get() == shape {
                Added::Seen
            } else {
                Added::Collision
            }),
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
        let mut w = ChunkWriter::create(&p, self.gz)?;
        let (mut lines, mut bytes) = (0usize, 0u64);
        for l in self.buf.drain(..) {
            w.write_all(l.as_bytes())?;
            w.write_all(b"\n")?;
            lines += 1;
            bytes += l.len() as u64 + 1;
        }
        w.finish()?;
        self.bytes = 0;
        self.chunks.push(Chunk {
            path: p,
            lines,
            bytes,
        });
        #[cfg(test)]
        {
            self.chunks_written += 1;
        }
        Ok(())
    }

    /// Writes `header` and every distinct line in byte order to `path` (through
    /// `<path>.tmp`, renamed into place; gzip when `path` ends in `.gz`). Returns
    /// the number of lines written.
    /// The chunk directory is removed when the spill is dropped, here or on any
    /// earlier failure.
    pub(crate) fn finish(mut self, path: &Path, header: &str) -> Result<usize, String> {
        self.flush()
            .map_err(|e| e.to_string())
            .and_then(|()| self.merge(path, header))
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
                let mut w = ChunkWriter::create(&p, self.gz)
                    .map_err(|e| format!("{}: {e}", p.display()))?;
                merge_files(group, self.gz, &mut w)?;
                w.finish().map_err(|e| format!("{}: {e}", p.display()))?;
                for c in group {
                    let _ = fs::remove_file(&c.path);
                }
                let lines = group.iter().map(|c| c.lines).sum();
                let bytes = group.iter().map(|c| c.bytes).sum();
                next.push(Chunk {
                    path: p,
                    lines,
                    bytes,
                });
            }
            level = next;
            pass += 1;
        }
        self.chunks = level;
        let mut tmp = path.as_os_str().to_owned();
        tmp.push(".tmp");
        let tmp = PathBuf::from(tmp);
        let written = (|| -> Result<usize, String> {
            let mut w = SummaryWriter::create(&tmp, gz_by_name(path)).map_err(|e| e.to_string())?;
            writeln!(w, "{header}").map_err(|e| e.to_string())?;
            let n = merge_files(&self.chunks, self.gz, &mut w)?;
            w.finish().map_err(|e| e.to_string())?;
            fs::rename(&tmp, path).map_err(|e| e.to_string())?;
            Ok(n)
        })();
        if written.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        written.map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// A chunk file and the counts recorded when it was written (uncompressed bytes, `\n` included).
struct Chunk {
    path: PathBuf,
    lines: usize,
    bytes: u64,
}

/// The k-way merge of the sorted chunk files `srcs` (gzip when `gz`) into `w`, one line and `\n`
/// each; the number of lines. An empty chunk, one of the other kind, or one whose line or byte
/// count is not the recorded one, is refused.
fn merge_files<W: Write>(srcs: &[Chunk], gz: bool, w: &mut W) -> Result<usize, String> {
    let mut readers = Vec::with_capacity(srcs.len());
    for Chunk { path: c, .. } in srcs {
        let r = summary_io::open(c).map_err(|e| format!("{}: {e}", c.display()))?;
        let is_gz = matches!(r.get_ref(), summary_io::SummarySource::Gz(_));
        if is_gz != gz {
            return Err(format!(
                "{}: a {} chunk in a {} spill (a truncated or replaced chunk)",
                c.display(),
                if is_gz { "gzip" } else { "plain" },
                if gz { "gzip" } else { "plain" }
            ));
        }
        if fs::metadata(c)
            .map_err(|e| format!("{}: {e}", c.display()))?
            .len()
            == 0
        {
            return Err(format!(
                "{}: an empty chunk (truncated or emptied: none is written empty)",
                c.display()
            ));
        }
        readers.push(ChunkLines {
            r,
            lines: 0,
            bytes: 0,
        });
    }
    let mut heap = BinaryHeap::new();
    for (i, r) in readers.iter_mut().enumerate() {
        if let Some(l) = r.next() {
            heap.push(Reverse((
                l.map_err(|e| format!("{}: {e}", srcs[i].path.display()))?,
                i,
            )));
        }
    }
    let mut n = 0usize;
    while let Some(Reverse((l, i))) = heap.pop() {
        w.write_all(l.as_bytes())
            .and_then(|()| w.write_all(b"\n"))
            .map_err(|e| e.to_string())?;
        n += 1;
        if let Some(next) = readers[i].next() {
            heap.push(Reverse((
                next.map_err(|e| format!("{}: {e}", srcs[i].path.display()))?,
                i,
            )));
        }
    }
    for (c, r) in srcs.iter().zip(&readers) {
        if (r.lines, r.bytes) != (c.lines, c.bytes) {
            return Err(format!(
                "{}: {} lines, {} bytes read; {} lines, {} bytes written (a truncated or altered chunk)",
                c.path.display(),
                r.lines,
                r.bytes,
                c.lines,
                c.bytes
            ));
        }
    }
    Ok(n)
}

/// A chunk's lines with exactly the final `\n` removed (`BufRead::lines` would also drop a `\r`);
/// a last line without its `\n` is an error. Counts the lines and bytes read.
struct ChunkLines {
    r: SummaryReader,
    lines: usize,
    bytes: u64,
}

impl Iterator for ChunkLines {
    type Item = std::io::Result<String>;
    fn next(&mut self) -> Option<Self::Item> {
        let mut l = String::new();
        match self.r.read_line(&mut l) {
            Ok(0) => None,
            // Every chunk line was written with its `\n`; a last line without one is a damaged chunk.
            Ok(k) if l.ends_with('\n') => {
                self.lines += 1;
                self.bytes += k as u64;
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

/// A chunk file being written: plain, or gzip at [`CHUNK_GZIP_LEVEL`] (header with mtime 0).
enum ChunkWriter {
    Plain(BufWriter<fs::File>),
    Gz(BufWriter<GzEncoder<fs::File>>),
}

impl ChunkWriter {
    fn create(p: &Path, gz: bool) -> std::io::Result<Self> {
        let f = fs::File::create(p)?;
        Ok(if gz {
            ChunkWriter::Gz(BufWriter::new(
                GzBuilder::new()
                    .mtime(0)
                    .write(f, Compression::new(CHUNK_GZIP_LEVEL)),
            ))
        } else {
            ChunkWriter::Plain(BufWriter::new(f))
        })
    }

    /// Flushes everything, the gzip trailer included (not synced: chunks are scratch files).
    fn finish(self) -> std::io::Result<()> {
        match self {
            ChunkWriter::Plain(w) => w.into_inner().map_err(|e| e.into_error()).map(drop),
            ChunkWriter::Gz(w) => w
                .into_inner()
                .map_err(|e| e.into_error())?
                .finish()
                .map(drop),
        }
    }
}

impl Write for ChunkWriter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        match self {
            ChunkWriter::Plain(w) => w.write(buf),
            ChunkWriter::Gz(w) => w.write(buf),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        match self {
            ChunkWriter::Plain(w) => w.flush(),
            ChunkWriter::Gz(w) => w.flush(),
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
