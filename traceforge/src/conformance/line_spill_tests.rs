//! `LineSpill` (`export --stream`) tested directly, from its contract: the output is the header
//! and the distinct lines in byte order whatever the chunk size; `add` answers `New` for a line
//! first met, `Seen` for a line met again with the same shape, `Collision` for a line met again
//! with another shape; the chunk directory is gone after `finish` and after a drop without
//! `finish`; a missing parent of the output is refused. Expectations come from a `BTreeMap`
//! model of the same inputs, not from the spill's output.

use super::*;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A scratch directory, removed when the test ends unless it panicked (kept for inspection).
struct Scratch(PathBuf);

impl std::ops::Deref for Scratch {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

fn scratch() -> Scratch {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let p = std::env::temp_dir().join(format!(
        "tf-linespill-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    Scratch(p)
}

fn chunks_of(out: &Path) -> PathBuf {
    let mut d = out.as_os_str().to_owned();
    d.push(".chunks");
    PathBuf::from(d)
}

fn tmp_of(out: &Path) -> PathBuf {
    let mut d = out.as_os_str().to_owned();
    d.push(".tmp");
    PathBuf::from(d)
}

/// A fixed-seed LCG: the test needs varied, reproducible input, not good randomness.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

/// Lines with shared prefixes, varied lengths, bytes above ASCII (byte order, not char order)
/// and a JSON-like shape, drawn from a small pool so duplicates are frequent.
fn pool() -> Vec<String> {
    let mut v = Vec::new();
    for i in 0..120u32 {
        v.push(format!(
            "{{\"statuses\":{{\"v\":\"done\"}},\"words\":{{\"v\":[{{\"s\":{i}}}]}},\"counts\":[]}}"
        ));
    }
    for s in [
        "a",
        "ab",
        "abc",
        "b",
        "B",
        "~",
        "é",
        "z\u{e9}",
        "\u{10000}",
        "",
        " ",
        "0",
        "00",
        "1",
    ] {
        v.push(s.to_owned());
    }
    v
}

/// Runs `n` random adds at `chunk` bytes; checks each `Added` against the model and the file
/// against the model's sorted distinct lines.
fn run(chunk: usize, n: usize, seed: u64) {
    let d = scratch();
    let out = d.join("o.jsonl");
    let pool = pool();
    let mut rng = Lcg(seed);
    let mut model: BTreeMap<String, u128> = BTreeMap::new();
    let mut sp = LineSpill::new(&out, chunk).unwrap();
    assert!(chunks_of(&out).is_dir());
    let (mut news, mut seens, mut colls) = (0, 0, 0);
    for _ in 0..n {
        let line = pool[(rng.next() as usize) % pool.len()].clone();
        // The shape a line first gets is fixed per line; one add in eight uses another.
        let base = (line.len() as u128) << 64 | 7;
        let shape = if rng.next().is_multiple_of(8) {
            base + 1
        } else {
            base
        };
        let want = match model.get(&line) {
            None => {
                model.insert(line.clone(), shape);
                Added::New
            }
            Some(s) if *s == shape => Added::Seen,
            Some(_) => Added::Collision,
        };
        let got = sp.add(line.clone(), shape).unwrap();
        assert_eq!(got, want, "line {line:?} shape {shape}");
        match got {
            Added::New => news += 1,
            Added::Seen => seens += 1,
            Added::Collision => colls += 1,
        }
        assert_eq!(sp.lines(), model.len());
    }
    assert!(
        news > 50 && seens > 50 && colls > 5,
        "{news} {seens} {colls}: the input exercises all three"
    );
    let chunks = sp.chunks.len();
    let header = "{\"format\":1,\"h\":\"x\"}";
    let n_written = sp.finish(&out, header).unwrap();
    // BTreeMap<String,_> iterates in `str` order, which is byte order.
    let want: Vec<&String> = model.keys().collect();
    let mut text = format!("{header}\n");
    for l in &want {
        text.push_str(l);
        text.push('\n');
    }
    assert_eq!(n_written, want.len());
    assert_eq!(
        fs::read_to_string(&out).unwrap(),
        text,
        "chunk {chunk}: {chunks} chunks"
    );
    assert!(
        !chunks_of(&out).exists(),
        "chunk directory left after finish"
    );
    assert!(!tmp_of(&out).exists(), ".tmp left after finish");
    println!(
        "chunk {chunk}: {n} adds, {} lines, {chunks} chunks",
        want.len()
    );
}

#[test]
fn one_line_per_chunk() {
    run(1, 400, 1);
}

#[test]
fn a_few_lines_per_chunk() {
    for (chunk, seed) in [(64, 2), (300, 3), (1000, 4)] {
        run(chunk, 400, seed);
    }
}

#[test]
fn one_chunk_only() {
    run(CHUNK_BYTES, 400, 5);
}

#[test]
fn the_merge_is_in_byte_order_across_chunks() {
    // Chunk 1 holds `b`, chunk 2 `a` and `é`, chunk 3 `B`: the merge interleaves them.
    let d = scratch();
    let out = d.join("o");
    let mut sp = LineSpill::new(&out, 2).unwrap();
    for l in ["b", "é", "a", "B"] {
        assert_eq!(sp.add(l.to_owned(), 0).unwrap(), Added::New);
    }
    assert_eq!(sp.add("a".to_owned(), 0).unwrap(), Added::Seen);
    assert_eq!(sp.add("a".to_owned(), 1).unwrap(), Added::Collision);
    // A collision neither adds the line nor changes its shape.
    assert_eq!(sp.add("a".to_owned(), 0).unwrap(), Added::Seen);
    assert!(sp.chunks.len() >= 2, "{} chunks", sp.chunks.len());
    assert_eq!(sp.finish(&out, "H").unwrap(), 4);
    assert_eq!(fs::read_to_string(&out).unwrap(), "H\nB\na\nb\né\n");
}

#[test]
fn an_empty_spill_writes_the_header_only() {
    let d = scratch();
    let out = d.join("o");
    let sp = LineSpill::new(&out, 1).unwrap();
    assert_eq!(sp.finish(&out, "H").unwrap(), 0);
    assert_eq!(fs::read_to_string(&out).unwrap(), "H\n");
    assert!(!chunks_of(&out).exists());
}

#[test]
fn a_drop_without_finish_removes_the_chunks() {
    let d = scratch();
    let out = d.join("o");
    {
        let mut sp = LineSpill::new(&out, 1).unwrap();
        for i in 0..20 {
            sp.add(format!("l{i}"), 0).unwrap();
        }
        assert!(fs::read_dir(chunks_of(&out)).unwrap().count() >= 20);
    }
    assert!(
        !chunks_of(&out).exists(),
        "chunk directory left after a drop"
    );
    assert!(!out.exists() && !tmp_of(&out).exists());
}

#[test]
fn a_failed_finish_leaves_nothing() {
    // The output is a directory: the rename fails.
    let d = scratch();
    let out = d.join("o");
    fs::create_dir(&out).unwrap();
    let mut sp = LineSpill::new(&out, 1).unwrap();
    for i in 0..5 {
        sp.add(format!("l{i}"), 0).unwrap();
    }
    assert!(sp.finish(&out, "H").is_err());
    assert!(out.is_dir(), "the directory is untouched");
    assert!(!chunks_of(&out).exists() && !tmp_of(&out).exists());
}

#[test]
fn a_missing_parent_is_refused() {
    let d = scratch();
    let out = d.join("nodir").join("o");
    assert!(LineSpill::new(&out, 1).is_err());
    assert!(!d.join("nodir").exists(), "the missing parent was created");
}

#[test]
fn stale_chunks_are_replaced() {
    let d = scratch();
    let out = d.join("o");
    fs::create_dir(chunks_of(&out)).unwrap();
    fs::write(chunks_of(&out).join("000000"), "stale\n").unwrap();
    let mut sp = LineSpill::new(&out, 1).unwrap();
    sp.add("x".to_owned(), 0).unwrap();
    sp.finish(&out, "H").unwrap();
    assert_eq!(fs::read_to_string(&out).unwrap(), "H\nx\n");
}

// ------------------------------------------------------------------ fan-in --

/// `n` distinct lines (with duplicates and the order scrambled), one chunk per `per` lines.
fn spill_with(
    out: &Path,
    n: usize,
    per: usize,
    fan_in: usize,
    seed: u64,
) -> (LineSpill, Vec<String>) {
    let mut sp = LineSpill::new(out, 1).unwrap();
    sp.set_fan_in(fan_in);
    let mut rng = Lcg(seed);
    let lines: Vec<String> = (0..n)
        .map(|i| format!("{{\"l\":{},\"r\":{}}}", i, rng.next() % 1000))
        .collect();
    let mut order: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        order.swap(i, (rng.next() as usize) % (i + 1));
    }
    // Chunk size 1 flushes on every add; to put `per` lines in a chunk, buffer them by hand.
    sp.chunk_bytes = usize::MAX;
    for (k, &i) in order.iter().enumerate() {
        assert_eq!(sp.add(lines[i].clone(), 0).unwrap(), Added::New);
        assert_eq!(sp.add(lines[i].clone(), 0).unwrap(), Added::Seen);
        if (k + 1) % per == 0 {
            sp.flush().unwrap();
        }
    }
    sp.flush().unwrap();
    let mut want = lines;
    want.sort();
    (sp, want)
}

fn expect_file(out: &Path, header: &str, want: &[String]) {
    let mut text = format!("{header}\n");
    for l in want {
        text.push_str(l);
        text.push('\n');
    }
    assert_eq!(fs::read_to_string(out).unwrap(), text);
}

#[test]
fn fan_in_two_and_three_over_several_passes() {
    // (fan_in, chunks): 2 and 3 with chunk counts below, at, just above and far above fan_in.
    for (fan_in, chunks) in [
        (2, 1),
        (2, 2),
        (2, 3),
        (2, 17),
        (2, 64),
        (3, 3),
        (3, 4),
        (3, 10),
        (3, 28),
        (3, 100),
    ] {
        let d = scratch();
        let out = d.join("o");
        let (sp, want) = spill_with(
            &out,
            chunks * 5,
            5,
            fan_in,
            fan_in as u64 * 1000 + chunks as u64,
        );
        assert_eq!(sp.chunks.len(), chunks);
        assert_eq!(
            sp.finish(&out, "H").unwrap(),
            want.len(),
            "fan_in {fan_in} chunks {chunks}"
        );
        expect_file(&out, "H", &want);
        assert!(
            !chunks_of(&out).exists() && !tmp_of(&out).exists(),
            "fan_in {fan_in} chunks {chunks}"
        );
    }
}

/// Descriptors of this process that point into `dir` or at `tmp` (other tests' files are
/// elsewhere, so parallel tests do not count).
fn open_under(dir: &Path, tmp: &Path) -> usize {
    let Ok(rd) = fs::read_dir("/proc/self/fd") else {
        return 0;
    };
    rd.filter_map(|e| e.ok())
        .filter_map(|e| fs::read_link(e.path()).ok())
        .filter(|t| t.starts_with(dir) || t.starts_with(tmp))
        .count()
}

/// A sampler thread watches `/proc/self/fd` while a large merge runs: never more than fan_in
/// chunk files plus one output (an intermediate chunk or `<out>.tmp`) open at once. Sampling
/// can miss a peak, so this can only catch a violation; the peak seen is printed.
///
/// The check runs in a child process that runs this test alone. A sample lists the
/// descriptors, then reads each link; in the full suite another test can close a listed
/// descriptor in between and the merge reuse its number, so one sample counted more files
/// than were open at once (`fan_in 2: 4 files open at once` under load). Alone, the other
/// descriptors stay put and a sample counts at most the files open when it listed them.
#[test]
fn fan_in_bounds_the_open_files() {
    const CHILD: &str = "TRACEFORGE_FAN_IN_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let module = module_path!().split_once("::").unwrap().1;
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                &format!("{module}::fan_in_bounds_the_open_files"),
                "--exact",
                "--test-threads=1",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        print!("{stdout}");
        assert!(
            out.status.success() && stdout.contains("1 passed"),
            "child: {}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }
    if !Path::new("/proc/self/fd").is_dir() {
        println!("no /proc/self/fd: skipped");
        return;
    }
    for fan_in in [2usize, 3] {
        let d = scratch();
        let out = d.join("o");
        let (sp, want) = spill_with(&out, 60_000, 1_000, fan_in, 77 + fan_in as u64);
        let (dir, tmp) = (chunks_of(&out), tmp_of(&out));
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let sampler = {
            let stop = stop.clone();
            std::thread::spawn(move || {
                let (mut peak, mut samples) = (0usize, 0usize);
                while !stop.load(Ordering::Relaxed) {
                    peak = peak.max(open_under(&dir, &tmp));
                    samples += 1;
                }
                (peak, samples)
            })
        };
        let r = sp.finish(&out, "H");
        stop.store(true, Ordering::Relaxed);
        let (peak, samples) = sampler.join().unwrap();
        assert_eq!(r.unwrap(), want.len());
        expect_file(&out, "H", &want);
        println!("fan_in {fan_in}: peak {peak} open chunk/output files over {samples} samples");
        assert!(
            peak <= fan_in + 1,
            "fan_in {fan_in}: {peak} files open at once"
        );
        assert!(!chunks_of(&out).exists());
    }
}

// ----------------------------------------------------------- failure paths --

const OLD: &str = "OLD OUTPUT\n";

/// The output holds `OLD`, `<out>.tmp` does not exist (unless `tmp_is_ours`), no `.chunks`.
fn untouched(out: &Path, tmp_is_ours: bool) {
    assert_eq!(
        fs::read_to_string(out).unwrap(),
        OLD,
        "the existing output changed"
    );
    if !tmp_is_ours {
        assert!(
            fs::symlink_metadata(tmp_of(out)).is_err(),
            ".tmp left behind"
        );
    }
    assert!(!chunks_of(out).exists(), ".chunks left behind");
}

#[test]
fn flush_failure_chunk_directory_removed() {
    let d = scratch();
    let out = d.join("o");
    fs::write(&out, OLD).unwrap();
    {
        let mut sp = LineSpill::new(&out, 1).unwrap();
        sp.add("a".to_owned(), 0).unwrap();
        fs::remove_dir_all(chunks_of(&out)).unwrap();
        assert!(
            sp.add("b".to_owned(), 0).is_err(),
            "a flush into a removed directory"
        );
    }
    untouched(&out, false);
}

#[test]
fn flush_failure_chunk_directory_read_only() {
    use std::os::unix::fs::PermissionsExt;
    let d = scratch();
    let out = d.join("o");
    fs::write(&out, OLD).unwrap();
    {
        let mut sp = LineSpill::new(&out, 1).unwrap();
        fs::set_permissions(chunks_of(&out), fs::Permissions::from_mode(0o555)).unwrap();
        let r = sp.add("a".to_owned(), 0);
        let _ = fs::set_permissions(chunks_of(&out), fs::Permissions::from_mode(0o755));
        assert!(r.is_err(), "a flush into a read-only directory: {r:?}");
    }
    untouched(&out, false);
}

#[test]
fn chunk_read_failure_missing_chunk() {
    for fan_in in [64usize, 2] {
        let d = scratch();
        let out = d.join("o");
        fs::write(&out, OLD).unwrap();
        let (sp, _) = spill_with(&out, 50, 5, fan_in, 9);
        fs::remove_file(&sp.chunks[3].path).unwrap();
        assert!(sp.finish(&out, "H").is_err(), "fan_in {fan_in}");
        untouched(&out, false);
    }
}

#[test]
fn chunk_read_failure_invalid_utf8() {
    for fan_in in [64usize, 2] {
        let d = scratch();
        let out = d.join("o");
        fs::write(&out, OLD).unwrap();
        let (sp, _) = spill_with(&out, 50, 5, fan_in, 10);
        fs::write(&sp.chunks[7].path, b"{\"l\":\xff\xfe}\n").unwrap();
        let r = sp.finish(&out, "H");
        assert!(r.is_err(), "fan_in {fan_in}: {r:?}");
        untouched(&out, false);
    }
}

#[test]
fn output_write_failure_tmp_is_a_directory() {
    let d = scratch();
    let out = d.join("o");
    fs::write(&out, OLD).unwrap();
    fs::create_dir(tmp_of(&out)).unwrap();
    let (sp, _) = spill_with(&out, 20, 5, 2, 11);
    assert!(sp.finish(&out, "H").is_err());
    // The pre-existing `.tmp` directory is the test's, not a leftover; it stays as it was.
    assert!(tmp_of(&out).is_dir() && fs::read_dir(tmp_of(&out)).unwrap().count() == 0);
    untouched(&out, true);
}

#[test]
fn output_write_failure_device_full() {
    if !Path::new("/dev/full").exists() {
        println!("no /dev/full: skipped");
        return;
    }
    let d = scratch();
    let out = d.join("o");
    fs::write(&out, OLD).unwrap();
    std::os::unix::fs::symlink("/dev/full", tmp_of(&out)).unwrap();
    // Enough bytes to overflow the writer's buffer, so the failure is in the write itself.
    let (sp, _) = spill_with(&out, 4000, 500, 3, 12);
    let r = sp.finish(&out, "H");
    assert!(r.is_err(), "{r:?}");
    // The `.tmp` symlink is removed on failure (it is the write target); /dev/full survives.
    assert!(Path::new("/dev/full").exists());
    untouched(&out, false);
}

// ---------------------------------------------------------------- raw `\r` --

#[test]
fn raw_carriage_returns_survive_the_merge() {
    for (chunk, fan_in) in [(1usize, 2usize), (1, 64), (CHUNK_BYTES, 64)] {
        let d = scratch();
        let out = d.join("o");
        let mut sp = LineSpill::new(&out, chunk).unwrap();
        sp.set_fan_in(fan_in);
        let lines = ["x\r", "x", "\r", "\r\r", "a\rb", "y\r", "", "z"];
        for l in lines {
            assert_eq!(sp.add(l.to_owned(), 0).unwrap(), Added::New, "{l:?}");
        }
        assert_eq!(sp.finish(&out, "H").unwrap(), lines.len());
        let mut want: Vec<&str> = lines.to_vec();
        want.sort();
        let mut text = String::from("H\n");
        for l in want {
            text.push_str(l);
            text.push('\n');
        }
        assert_eq!(
            fs::read(&out).unwrap(),
            text.into_bytes(),
            "chunk {chunk} fan_in {fan_in}"
        );
    }
}

// --------------------------------------------------------- truncated chunk --

/// A chunk whose last line lost its `\n` (its last byte dropped) is refused, in the final
/// merge (fan-in 64) and in an intermediate pass (fan-in 2).
#[test]
fn chunk_read_failure_truncated_chunk() {
    for fan_in in [64usize, 2] {
        for victim in [0usize, 5, 9] {
            let d = scratch();
            let out = d.join("o");
            fs::write(&out, OLD).unwrap();
            let (sp, _) = spill_with(&out, 50, 5, fan_in, 13);
            assert_eq!(sp.chunks.len(), 10);
            let c = &sp.chunks[victim].path;
            let mut bytes = fs::read(c).unwrap();
            assert_eq!(bytes.pop(), Some(b'\n'));
            fs::write(c, &bytes).unwrap();
            let r = sp.finish(&out, "H");
            assert!(r.is_err(), "fan_in {fan_in} chunk {victim}: {r:?}");
            println!("fan_in {fan_in} chunk {victim}: {}", r.unwrap_err());
            untouched(&out, false);
        }
    }
}

// ------------------------------------------- stale chunk removal (item 4, round 2) --
//
// `stale_chunks` validates; `remove_stale` then removes only the validated names, one
// `remove_file` each, after checking the directory's identity and each entry's kind; a change
// refuses with "<dir> changed while its stale chunks were removed; remove it" and leaves the
// rest. Deterministic: validate, mutate the tree, then call `remove_stale` directly.

const NAMES: [&str; 4] = ["000000", "000001", "m000-000000", "000002.tmp"];

/// A stale chunk directory `<root>/o.chunks` with `NAMES`, validated: (dir, names, id).
fn validated(root: &Path) -> (PathBuf, Vec<std::ffi::OsString>, Option<(u64, u64)>) {
    let dir = root.join("o.chunks");
    fs::create_dir(&dir).unwrap();
    for n in NAMES {
        fs::write(dir.join(n), format!("{n}\n")).unwrap();
    }
    let m = fs::symlink_metadata(&dir).unwrap();
    let names = stale_chunks(&dir)
        .unwrap()
        .expect("a stale chunk directory");
    assert_eq!(names.len(), NAMES.len());
    (dir, names, dir_id(&m))
}

fn refused_as_changed(r: std::io::Result<()>, dir: &Path) {
    let e = r.expect_err("must refuse");
    assert_eq!(
        e.to_string(),
        format!(
            "{} changed while its stale chunks were removed; remove it",
            dir.display()
        )
    );
}

#[test]
fn stale_untouched_tree_is_removed() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    fs::write(d.join("neighbour"), "n\n").unwrap();
    remove_stale(&dir, &names, id).unwrap();
    assert!(fs::symlink_metadata(&dir).is_err(), "removed");
    assert_eq!(fs::read_to_string(d.join("neighbour")).unwrap(), "n\n");
}

#[test]
fn stale_file_added_after_validation_is_refused() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    fs::write(dir.join("user-notes.txt"), "mine\n").unwrap();
    refused_as_changed(remove_stale(&dir, &names, id), &dir);
    assert!(dir.is_dir(), "the directory survives");
    assert_eq!(
        fs::read_to_string(dir.join("user-notes.txt")).unwrap(),
        "mine\n"
    );
}

#[test]
fn stale_file_replaced_by_a_directory_is_refused() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    let victim = dir.join("000001");
    fs::remove_file(&victim).unwrap();
    fs::create_dir(&victim).unwrap();
    fs::write(victim.join("inner"), "keep\n").unwrap();
    refused_as_changed(remove_stale(&dir, &names, id), &dir);
    assert_eq!(
        fs::read_to_string(victim.join("inner")).unwrap(),
        "keep\n",
        "contents survive"
    );
}

#[test]
fn stale_file_replaced_by_a_symlink_keeps_the_target() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    let target = d.join("outside.txt");
    fs::write(&target, "outside\n").unwrap();
    let victim = dir.join("000000");
    fs::remove_file(&victim).unwrap();
    std::os::unix::fs::symlink(&target, &victim).unwrap();
    let r = remove_stale(&dir, &names, id);
    // Either refused (not a regular file) or the link unlinked: the target must survive.
    println!("symlink entry: {r:?}");
    assert_eq!(
        fs::read_to_string(&target).unwrap(),
        "outside\n",
        "the target survives"
    );
    refused_as_changed(r, &dir);
}

#[test]
fn stale_dir_renamed_and_replaced_is_refused() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    fs::rename(&dir, d.join("moved")).unwrap();
    fs::create_dir(&dir).unwrap();
    for n in NAMES {
        fs::write(dir.join(n), "new dir\n").unwrap();
    }
    refused_as_changed(remove_stale(&dir, &names, id), &dir);
    for n in NAMES {
        assert_eq!(
            fs::read_to_string(dir.join(n)).unwrap(),
            "new dir\n",
            "the new directory untouched"
        );
        assert_eq!(
            fs::read_to_string(d.join("moved").join(n)).unwrap(),
            format!("{n}\n"),
            "the moved one too"
        );
    }
}

#[test]
fn stale_dir_replaced_by_a_symlink_is_refused_before_any_unlink() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    // The target holds the same names: an unlink through the link would show there.
    let target = d.join("target");
    fs::create_dir(&target).unwrap();
    for n in NAMES {
        fs::write(target.join(n), "target\n").unwrap();
    }
    fs::rename(&dir, d.join("moved")).unwrap();
    std::os::unix::fs::symlink(&target, &dir).unwrap();
    refused_as_changed(remove_stale(&dir, &names, id), &dir);
    for n in NAMES {
        assert_eq!(
            fs::read_to_string(target.join(n)).unwrap(),
            "target\n",
            "the target untouched"
        );
    }
    assert!(
        fs::symlink_metadata(&dir).unwrap().file_type().is_symlink(),
        "the link stays"
    );
}

#[test]
fn stale_file_deleted_meanwhile_is_fine() {
    let d = scratch();
    let (dir, names, id) = validated(&d);
    fs::remove_file(dir.join("000001")).unwrap();
    fs::remove_file(dir.join("000002.tmp")).unwrap();
    remove_stale(&dir, &names, id).unwrap();
    assert!(fs::symlink_metadata(&dir).is_err());
}

/// The same identity checks as the export sees them: `LineSpill::new` over a stale directory
/// whose validated file became a directory is refused (here before any change: `stale_chunks`
/// itself refuses a non-file entry), and the contents survive.
#[test]
fn stale_new_refuses_a_subdirectory_and_keeps_it() {
    let d = scratch();
    let out = d.join("o");
    let dir = chunks_of(&out);
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("000000"), "x\n").unwrap();
    fs::create_dir(dir.join("000001")).unwrap();
    fs::write(dir.join("000001").join("inner"), "keep\n").unwrap();
    let e = LineSpill::new(&out, 1).err().expect("refused");
    assert!(
        e.to_string()
            .contains("is not a chunk directory left by an export"),
        "{e}"
    );
    assert_eq!(fs::read_to_string(dir.join("000000")).unwrap(), "x\n");
    assert_eq!(
        fs::read_to_string(dir.join("000001").join("inner")).unwrap(),
        "keep\n"
    );
}
