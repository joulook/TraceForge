//! `N2` (compact export): summary files written and read either plain or gzip-compressed.
//!
//! **Writing.** A summary file whose path ends in `.gz` (the last extension, case-sensitive) is
//! written through a gzip encoder ([`SummaryWriter`]): `flate2`'s pure-Rust `miniz_oxide` backend,
//! level [`GZIP_LEVEL`], a header with no file name, no comment, no extra field and mtime 0 (`flate2`
//! writes OS byte 255), so the bytes depend only on the content, the `flate2` version and the
//! level. Every other path is written plain, as before. The decompressed bytes are exactly the
//! plain file's: the encoder sees the same writes.
//!
//! **Reading.** A summary file is opened through [`open`], which detects gzip by the file's first
//! two bytes (`1f 8b`), not by its name, and decompresses transparently; any other file is read
//! as it is. So old plain files, plain files from JMC and compressed files mix freely. A plain
//! summary file starts with `{`, never with `1f 8b`. The gzip stream may have several members (as
//! `zcat` reads them). A truncated or corrupt stream (a bad header, a bad deflate block, a missing
//! trailer or a trailer whose CRC-32 or length disagrees) is a read error, never a shorter file.
//! The detection reads the two bytes without seeking, so pipes still work.

use std::fs;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;

use flate2::bufread::MultiGzDecoder;
use flate2::write::GzEncoder;
use flate2::{Compression, GzBuilder};

/// The gzip level of a compressed summary file.
pub(crate) const GZIP_LEVEL: u32 = 6;

/// The buffer in front of the encoder: the writers write one line at a time.
const GZ_BUF: usize = 64 << 10;

/// Whether a summary file written to `path` is compressed: its last extension is `gz`.
pub(crate) fn gz_by_name(path: &Path) -> bool {
    path.extension().is_some_and(|e| e == "gz")
}

/// A summary file being written (to its `.tmp`): plain, or through the gzip encoder.
pub(crate) struct SummaryWriter(Out);

enum Out {
    Plain(BufWriter<fs::File>),
    Gz(BufWriter<GzEncoder<fs::File>>),
}

impl SummaryWriter {
    /// Creates `file`, compressed when `gzip` (callers pass [`gz_by_name`] of the final path).
    pub(crate) fn create(file: &Path, gzip: bool) -> io::Result<Self> {
        let f = fs::File::create(file)?;
        Ok(SummaryWriter(if gzip {
            let enc = GzBuilder::new()
                .mtime(0)
                .write(f, Compression::new(GZIP_LEVEL));
            Out::Gz(BufWriter::with_capacity(GZ_BUF, enc))
        } else {
            Out::Plain(BufWriter::new(f))
        }))
    }

    /// Flushes everything (the gzip trailer included) and syncs the file to disk.
    pub(crate) fn finish(self) -> io::Result<()> {
        let f = match self.0 {
            Out::Plain(w) => w.into_inner().map_err(|e| e.into_error())?,
            Out::Gz(w) => w.into_inner().map_err(|e| e.into_error())?.finish()?,
        };
        f.sync_all()
    }
}

impl Write for SummaryWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match &mut self.0 {
            Out::Plain(w) => w.write(buf),
            Out::Gz(w) => w.write(buf),
        }
    }

    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        match &mut self.0 {
            Out::Plain(w) => w.write_all(buf),
            Out::Gz(w) => w.write_all(buf),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match &mut self.0 {
            Out::Plain(w) => w.flush(),
            Out::Gz(w) => w.flush(),
        }
    }
}

/// The file with its first bytes (read for the detection) put back in front.
type Head = io::Chain<io::Cursor<Vec<u8>>, fs::File>;

/// A summary file's bytes, decompressed if it is gzip.
pub(crate) enum SummarySource {
    Plain(Head),
    Gz(Box<MultiGzDecoder<BufReader<Head>>>),
}

/// A summary file opened for reading (see [`open`]).
pub(crate) type SummaryReader = BufReader<SummarySource>;

impl Read for SummarySource {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            SummarySource::Plain(r) => r.read(buf),
            SummarySource::Gz(r) => r.read(buf).map_err(gz_error),
        }
    }
}

/// A decoder error, named as one.
fn gz_error(e: io::Error) -> io::Error {
    if e.kind() == io::ErrorKind::Interrupted {
        return e;
    }
    io::Error::new(
        e.kind(),
        format!("the gzip stream is truncated or corrupt: {e}"),
    )
}

/// Opens the summary file at `path`, decompressing it when its first two bytes are `1f 8b`.
pub(crate) fn open(path: &Path) -> io::Result<SummaryReader> {
    let mut f = fs::File::open(path)?;
    let mut magic = [0u8; 2];
    let mut n = 0;
    while n < magic.len() {
        match f.read(&mut magic[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    let head: Head = io::Cursor::new(magic[..n].to_vec()).chain(f);
    Ok(BufReader::new(if magic[..n] == [0x1f, 0x8b] {
        SummarySource::Gz(Box::new(MultiGzDecoder::new(BufReader::new(head))))
    } else {
        SummarySource::Plain(head)
    }))
}

/// The whole summary file at `path` as text (decompressed if it is gzip), as `fs::read_to_string`.
pub(crate) fn read_to_string(path: &Path) -> io::Result<String> {
    let mut s = String::new();
    open(path)?.read_to_string(&mut s)?;
    Ok(s)
}
