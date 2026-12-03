//! `export --stream --threads N` through the crate-internal API,
//! tested from its contract, not from the code's output: `export_partitioned_inner(.., true)`
//! against the in-memory partitioned export (`.., false`) and the sequential `export_with`, with
//! a small spill chunk (`ExportPSeams::chunk_bytes`) and small worker maps (`flush_entries`) so
//! that chunks and flushes happen during the exploration; the spill's failure seam
//! (`spill_fail_at`); and the threshold, spec-error, cancelled and panic paths. After every
//! failing call: an existing output unchanged, no `<out>.tmp`, no `<out>.chunks` (checked when
//! the call returns), and a good run to the same path in the same process succeeds (a spill that
//! outlived its call would remove the next run's chunk directory).
//!
//! The program `bits(k)`: the visible `v` sends itself `k` nondet bits (`u32`, one message
//! each, never received). Hand-derived: 2^k executions, all complete, 2^k distinct lines, no
//! thread ids (so the sequential export is a reference too).

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use crate::conformance::config::{ConfBuilder, ConfConfig, Engine, IndexKind};
use crate::conformance::export_p::{export_partitioned_inner, ExportPRun, ExportPSeams};
use crate::conformance::interchange::{export_with, ExportError, ExportSeams};
use crate::conformance::interchange_default_tests::{header, named};
use crate::{Config, ConsType};

fn scratch(name: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let d = std::env::temp_dir().join(format!(
        "pstream-{}-{name}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn with_suffix(p: &Path, s: &str) -> PathBuf {
    let mut o = p.as_os_str().to_owned();
    o.push(s);
    PathBuf::from(o)
}

fn no_leftovers(out: &Path, what: &str) {
    assert!(
        !with_suffix(out, ".tmp").exists(),
        "{what}: {}.tmp left",
        out.display()
    );
    assert!(
        !with_suffix(out, ".chunks").exists(),
        "{what}: {}.chunks left",
        out.display()
    );
}

fn bits(k: usize) {
    named("v", move || {
        let me = crate::thread::current().id();
        for _ in 0..k {
            crate::send_msg(me, crate::nondet() as u32);
        }
    })
    .join()
    .unwrap();
}

fn cc_with(threads: usize, flush: usize, config: Config, visible: &[&str]) -> ConfConfig {
    let mut b = ConfBuilder::new()
        .config(config)
        .visible_threads(visible.iter().map(|s| (*s).to_owned()))
        .engine(Engine::SverifyP)
        .index(IndexKind::Set)
        .flush_entries(flush);
    b = b.threads(threads);
    b.build().expect("a configuration")
}

fn cc(threads: usize, flush: usize) -> ConfConfig {
    let config = Config::builder()
        .with_cons_type(ConsType::Bag)
        .with_seed(0)
        .build();
    cc_with(threads, flush, config, &["v"])
}

fn seams(chunk: Option<usize>, fail_at: Option<usize>, cancel_at: Option<usize>) -> ExportPSeams {
    ExportPSeams {
        chunk_bytes: chunk,
        spill_fail_at: fail_at,
        cancel_at,
    }
}

fn stream_run<P>(
    cc: &ConfConfig,
    s: ExportPSeams,
    out: &Path,
    p: P,
) -> Result<ExportPRun, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_partitioned_inner(cc, p, &header("ps"), out, s, true)
}

fn mem_run<P>(cc: &ConfConfig, out: &Path, p: P) -> Result<ExportPRun, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_partitioned_inner(cc, p, &header("ps"), out, ExportPSeams::default(), false)
}

/// The in-memory partitioned export of `bits(k)` at `threads`: its bytes.
fn reference(threads: usize, k: usize) -> Vec<u8> {
    let d = scratch("ref");
    let out = d.join("m.jsonl");
    mem_run(&cc(threads, 4096), &out, move || bits(k)).expect("reference");
    std::fs::read(&out).unwrap()
}

/// A good streaming run to `out` right after a failing one: succeeds with the reference bytes.
fn good_after(out: &Path, threads: usize, what: &str) {
    let _ = std::fs::remove_file(out);
    let r = stream_run(&cc(threads, 7), seams(Some(64), None, None), out, || {
        bits(6)
    });
    assert!(
        r.is_ok(),
        "{what}: the good run after it: {:?}",
        r.err().map(|e| e.to_string())
    );
    assert_eq!(
        std::fs::read(out).unwrap(),
        reference(threads, 6),
        "{what}: the good run's bytes"
    );
    no_leftovers(out, what);
}

// ------------------------------------------------------- identity, memory --

#[test]
fn identity_and_memory_with_small_chunks_and_maps() {
    let k = 10;
    let d = scratch("id");
    let seq_out = d.join("seq.jsonl");
    let scc = {
        let config = Config::builder()
            .with_cons_type(ConsType::Bag)
            .with_seed(0)
            .build();
        ConfBuilder::new()
            .config(config)
            .visible_threads(["v".to_owned()])
            .engine(Engine::Stateful)
            .index(IndexKind::Set)
            .build()
            .unwrap()
    };
    export_with(
        &scc,
        move || bits(k),
        &header("ps"),
        &seq_out,
        ExportSeams::default(),
    )
    .expect("sequential");
    let seq = std::fs::read(&seq_out).unwrap();
    let total: usize = String::from_utf8(seq.clone())
        .unwrap()
        .lines()
        .skip(1)
        .map(str::len)
        .sum();
    let longest: usize = String::from_utf8(seq.clone())
        .unwrap()
        .lines()
        .skip(1)
        .map(str::len)
        .max()
        .unwrap();
    // The spill's buffer counts each line with its `\n`.
    let buffered_total = total + (1usize << k);
    for threads in [2usize, 4] {
        let mem_out = d.join(format!("mem{threads}.jsonl"));
        let mem = mem_run(&cc(threads, 4096), &mem_out, move || bits(k)).unwrap();
        assert_eq!(
            (mem.spill_peak_bytes, mem.spill_chunks),
            (0, 0),
            "map path: no spill"
        );
        assert_eq!(
            std::fs::read(&mem_out).unwrap(),
            seq,
            "in-memory partitioned = sequential"
        );
        for flush in [1usize, 7, 64, 4096] {
            for chunk in [1usize, 300, 1 << 20] {
                let what = format!("threads {threads} flush {flush} chunk {chunk}");
                let out = d.join(format!("s-{threads}-{flush}-{chunk}.jsonl"));
                let r = stream_run(
                    &cc(threads, flush),
                    seams(Some(chunk), None, None),
                    &out,
                    move || bits(k),
                )
                .unwrap_or_else(|e| panic!("{what}: {e}"));
                assert_eq!(std::fs::read(&out).unwrap(), seq, "{what}: bytes");
                no_leftovers(&out, &what);
                assert!(
                    r.max_worker_lines <= flush,
                    "{what}: max_worker_lines {}",
                    r.max_worker_lines
                );
                assert_eq!(r.merged_bytes, total, "{what}: merged_bytes");
                assert_eq!(
                    r.merged_bytes, mem.merged_bytes,
                    "{what}: merged_bytes vs in-memory"
                );
                assert_eq!(r.stats.lines, 1 << k, "{what}: lines");
                assert_eq!(r.stats.orders_held, 1 << k, "{what}: orders_held");
                assert_eq!(r.stats.graphs_complete, mem.stats.graphs_complete, "{what}");
                assert_eq!(r.stats.graphs_blocked, mem.stats.graphs_blocked, "{what}");
                assert_eq!(r.stats.graphs_complete, 1 << k, "{what}: hand-derived");
                // The spill buffer: a flush once `chunk` bytes are reached, so at most the
                // threshold plus the line that crossed it (and its `\n`).
                assert!(r.spill_peak_bytes > 0, "{what}: no bytes buffered");
                assert!(
                    r.spill_peak_bytes <= chunk + longest + 1,
                    "{what}: peak {} > {chunk} + {longest} + 1",
                    r.spill_peak_bytes
                );
                // Chunks written during the exploration (before `finish`): each holds at
                // least `chunk` bytes, and their bytes are part of the total.
                assert!(
                    r.spill_chunks * chunk <= buffered_total,
                    "{what}: {} chunks",
                    r.spill_chunks
                );
                if chunk == 1 {
                    // Every new line crosses the threshold: one chunk per distinct line.
                    assert_eq!(r.spill_chunks, 1 << k, "{what}");
                    assert_eq!(r.spill_peak_bytes, longest + 1, "{what}");
                } else if chunk >= buffered_total {
                    // Never reached: nothing spilled during the run, all buffered at the end.
                    assert_eq!(r.spill_chunks, 0, "{what}");
                    assert_eq!(r.spill_peak_bytes, buffered_total, "{what}");
                } else {
                    assert!(
                        r.spill_chunks > 1,
                        "{what}: {} chunks during the run",
                        r.spill_chunks
                    );
                }
            }
        }
    }
}

// --------------------------------------------------------- spill failure --

#[test]
fn injected_spill_failure_refuses_and_cleans_up() {
    let k = 10;
    let n = 1usize << k;
    for threads in [2usize, 4] {
        // Boundaries: the first add, one line in, the last add, and one past the end (no failure).
        for fail_at in [0usize, 1, 100, n - 1, n] {
            let what = format!("threads {threads} fail_at {fail_at}");
            let d = scratch("fail");
            let out = d.join("o.jsonl");
            std::fs::write(&out, "OLD\n").unwrap();
            let r = stream_run(
                &cc(threads, 7),
                seams(Some(300), Some(fail_at), None),
                &out,
                move || bits(k),
            );
            if fail_at >= n {
                assert!(r.is_ok(), "{what}: {:?}", r.err().map(|e| e.to_string()));
                continue;
            }
            match &r {
                Err(ExportError::Io(m)) => assert!(m.contains("injected"), "{what}: {m}"),
                Err(e) => panic!("{what}: not Io: {e}"),
                Ok(_) => panic!("{what}: accepted"),
            }
            assert_eq!(
                std::fs::read_to_string(&out).unwrap(),
                "OLD\n",
                "{what}: output changed"
            );
            no_leftovers(&out, &what);
            good_after(&out, threads, &what);
        }
    }
}

/// The failure cancels the run: executions far below the control's.
#[test]
fn injected_spill_failure_cancels() {
    let k = 12;
    let count = |fail: Option<usize>| {
        let d = scratch("cancel");
        let c = Arc::new(AtomicUsize::new(0));
        let c2 = Arc::clone(&c);
        let r = stream_run(
            &cc(2, 1),
            seams(Some(1 << 20), fail, None),
            &d.join("o"),
            move || {
                c2.fetch_add(1, Ordering::SeqCst);
                bits(k)
            },
        );
        no_leftovers(&d.join("o"), "cancel");
        (c.load(Ordering::SeqCst), r.is_ok())
    };
    let (control, ok) = count(None);
    assert!(ok);
    assert!(control >= 1 << k, "control {control}");
    let (curtailed, ok) = count(Some(0));
    assert!(!ok);
    println!("spill failure: {curtailed} executions against the control's {control}");
    assert!(
        curtailed * 2 < control,
        "{curtailed} executions against the control's {control}"
    );
}

// ---------------------------------------------------- other failure paths --

#[test]
fn cancelled_threshold_and_spec_errors_clean_up() {
    for threads in [2usize, 4] {
        // `cancel_at`: NotExhausted.
        let d = scratch("paths");
        let out = d.join("c.jsonl");
        std::fs::write(&out, "OLD\n").unwrap();
        let r = stream_run(
            &cc(threads, 7),
            seams(Some(64), None, Some(10)),
            &out,
            || bits(8),
        );
        assert!(
            matches!(r, Err(ExportError::NotExhausted(_))),
            "cancel_at: {:?}",
            r.err().map(|e| e.to_string())
        );
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "OLD\n");
        no_leftovers(&out, "cancel_at");
        good_after(&out, threads, "cancel_at");

        // A spec error (an assertion failing in some executions): SpecErrors.
        let out = d.join("e.jsonl");
        std::fs::write(&out, "OLD\n").unwrap();
        let r = stream_run(&cc(threads, 7), seams(Some(64), None, None), &out, || {
            named("v", || {
                let me = crate::thread::current().id();
                let mut all = true;
                for _ in 0..6 {
                    let b = crate::nondet();
                    all &= b;
                    crate::send_msg(me, b as u32);
                }
                crate::assert(!all);
            })
            .join()
            .unwrap();
        });
        assert!(
            matches!(r, Err(ExportError::SpecErrors(_))),
            "spec error: {:?}",
            r.err().map(|e| e.to_string())
        );
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "OLD\n");
        no_leftovers(&out, "spec error");
        good_after(&out, threads, "spec error");

        // The thread threshold: Threshold.
        let out = d.join("t.jsonl");
        std::fs::write(&out, "OLD\n").unwrap();
        let config = Config::builder()
            .with_cons_type(ConsType::Bag)
            .with_seed(0)
            .with_thread_threshold(2)
            .build();
        let tcc = cc_with(threads, 7, config, &["v"]);
        let r = stream_run(&tcc, seams(Some(64), None, None), &out, || {
            named("v", || {
                let me = crate::thread::current().id();
                for _ in 0..4 {
                    crate::send_msg(me, crate::nondet() as u32);
                }
            })
            .join()
            .unwrap();
            for i in 0..4 {
                named(&format!("h{i}"), || {}).join().unwrap();
            }
        });
        assert!(
            matches!(r, Err(ExportError::Threshold(_))),
            "threshold: {:?}",
            r.err().map(|e| e.to_string())
        );
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "OLD\n");
        no_leftovers(&out, "threshold");
        good_after(&out, threads, "threshold");
    }
}

// ------------------------------------------------------------------ panic --

/// `Debug` panics: the sink's encoding of the line panics inside a worker, and the panic
/// unwinds through the run (re-raised by the runner).
#[derive(Clone, PartialEq)]
struct Boom(u32);
impl std::fmt::Debug for Boom {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        panic!("Boom's Debug (test)")
    }
}

#[test]
fn panic_through_the_run_then_a_good_run_same_out() {
    for threads in [2usize, 4] {
        for i in 0..10 {
            let what = format!("threads {threads} round {i}");
            let d = scratch("panic");
            let out = d.join("o.jsonl");
            std::fs::write(&out, "OLD\n").unwrap();
            let c = cc(threads, 7);
            let o = out.clone();
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                stream_run(&c, seams(Some(64), None, None), &o, || {
                    named("v", || {
                        let me = crate::thread::current().id();
                        // Only on the last of 2^9 paths (all bits 1): by then other workers have
                        // run tasks and cached their `Must`s, which hold the export's shared state.
                        let mut all = true;
                        for _ in 0..9 {
                            let b = crate::nondet();
                            all &= b;
                            crate::send_msg(me, b as u32);
                        }
                        if all {
                            crate::send_msg(me, Boom(1));
                        }
                    })
                    .join()
                    .unwrap();
                })
            }));
            match &r {
                Err(_) => {}
                Ok(res) => panic!(
                    "{what}: no panic reached the caller: {:?}",
                    res.as_ref().err().map(|e| e.to_string())
                ),
            }
            assert_eq!(std::fs::read_to_string(&out).unwrap(), "OLD\n", "{what}");
            no_leftovers(&out, &what);
            good_after(&out, threads, &what);
        }
    }
}

// ==================================================================
// N2 option A: compressed spill chunks (line_spill.rs module doc)
// =========================================================================
//
// Derived from the doc: a `.gz` output gets gzip chunks (first-level and intermediate `m*`
// files), a plain output plain chunks; `CHUNK_BYTES` counts uncompressed bytes either way;
// a truncated or corrupt compressed chunk is a read error, never a shorter merge; the chunk
// directory is removed after the merge and on every failure.

mod gz_chunks {
    use super::*;
    use crate::conformance::interchange::export_with_store;
    use crate::conformance::line_spill::LineSpill;
    use std::io::Read;
    use std::sync::atomic::AtomicBool;

    fn gunzip(b: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        flate2::read::MultiGzDecoder::new(b)
            .read_to_end(&mut out)
            .expect("gunzip");
        out
    }

    /// What a sampler saw in `<out>.chunks`: (first-level chunks, intermediate `m*` files), each
    /// as (name, first two bytes), for files that already held two bytes.
    #[derive(Default, Debug)]
    struct Seen {
        first: Vec<(String, [u8; 2])>,
        inter: Vec<(String, [u8; 2])>,
    }

    /// Polls `dir` until `stop`; records each file's first two bytes once.
    fn sampler(dir: PathBuf, stop: Arc<AtomicBool>) -> std::thread::JoinHandle<Seen> {
        std::thread::spawn(move || {
            let mut seen = Seen::default();
            let mut names = std::collections::HashSet::new();
            while !stop.load(Ordering::Relaxed) {
                let Ok(rd) = std::fs::read_dir(&dir) else {
                    continue;
                };
                for e in rd.flatten() {
                    let name = e.file_name().to_string_lossy().into_owned();
                    if names.contains(&name) {
                        continue;
                    }
                    let mut b = [0u8; 2];
                    let ok = std::fs::File::open(e.path())
                        .and_then(|mut f| f.read_exact(&mut b))
                        .is_ok();
                    if ok {
                        names.insert(name.clone());
                        if name.starts_with('m') {
                            seen.inter.push((name, b));
                        } else {
                            seen.first.push((name, b));
                        }
                    }
                }
            }
            seen
        })
    }

    /// Lines that compress poorly (so intermediate files outgrow the writers' buffers), sorted
    /// order scrambled, each starting with `{`.
    fn noisy_lines(n: usize, seed: u64) -> Vec<String> {
        let mut x = seed;
        (0..n)
            .map(|i| {
                let mut s = format!("{{\"i\":{i},\"r\":\"");
                for _ in 0..6 {
                    x = x
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    s.push_str(&format!("{:016x}", x));
                }
                s.push_str("\"}");
                s
            })
            .collect()
    }

    /// Fills a spill at `out` (chunk `chunk` bytes, fan-in `fan_in`) with `lines`, finishes it
    /// under a sampler; returns (result, what was seen, peak_bytes, chunks_written).
    fn spill_run(
        out: &Path,
        lines: &[String],
        chunk: usize,
        fan_in: usize,
    ) -> (Result<usize, String>, Seen, usize, usize) {
        let mut sp = LineSpill::new(out, chunk).unwrap();
        sp.set_fan_in(fan_in);
        let stop = Arc::new(AtomicBool::new(false));
        let h = sampler(with_suffix(out, ".chunks"), Arc::clone(&stop));
        for l in lines {
            sp.add(l.clone(), 0).unwrap();
        }
        let (peak, chunks) = (sp.peak_bytes, sp.chunks_written);
        let r = sp.finish(out, "H");
        stop.store(true, Ordering::Relaxed);
        (r, h.join().unwrap(), peak, chunks)
    }

    // ----------------------------------------------------- items 1, 2, 4 at the spill level --

    #[test]
    fn gz_output_gz_chunks_plain_output_plain_chunks_same_counts() {
        let lines = noisy_lines(40_000, 7);
        let d = scratch("gzchunks");
        let (po, go) = (d.join("p.jsonl"), d.join("g.jsonl.gz"));
        for fan_in in [2usize, 3] {
            let _ = std::fs::remove_file(&po);
            let _ = std::fs::remove_file(&go);
            let (rp, sp_seen, peak_p, chunks_p) = spill_run(&po, &lines, 50_000, fan_in);
            let (rg, sg_seen, peak_g, chunks_g) = spill_run(&go, &lines, 50_000, fan_in);
            let what = format!("fan_in {fan_in}");
            assert_eq!(rp.as_ref().unwrap(), &lines.len(), "{what}");
            assert_eq!(rg.as_ref().unwrap(), &lines.len(), "{what}");
            // Item 4: uncompressed accounting, identical for plain and gz.
            assert_eq!(
                (peak_g, chunks_g),
                (peak_p, chunks_p),
                "{what}: peak/chunks"
            );
            assert!(chunks_p > 20, "{what}: {chunks_p} chunks");
            // Output bytes: plain unchanged (header + sorted lines); gz decompresses to it.
            let mut sorted = lines.clone();
            sorted.sort();
            let want = format!("H\n{}\n", sorted.join("\n"));
            assert_eq!(
                std::fs::read_to_string(&po).unwrap(),
                want,
                "{what}: plain output"
            );
            assert_eq!(
                gunzip(&std::fs::read(&go).unwrap()),
                want.into_bytes(),
                "{what}: gz output"
            );
            // Chunks: gz for the gz output, plain (`{`) for the plain one; intermediates too.
            println!(
                "{what}: seen plain {}+{} gz {}+{} (first-level + intermediate)",
                sp_seen.first.len(),
                sp_seen.inter.len(),
                sg_seen.first.len(),
                sg_seen.inter.len()
            );
            assert!(
                !sg_seen.first.is_empty() && !sg_seen.inter.is_empty(),
                "{what}: gz sampler saw {sg_seen:?}"
            );
            assert!(
                !sp_seen.first.is_empty() && !sp_seen.inter.is_empty(),
                "{what}: plain sampler saw nothing"
            );
            for (n, b) in sg_seen.first.iter().chain(&sg_seen.inter) {
                assert_eq!(b, &[0x1f, 0x8b], "{what}: gz chunk {n}");
            }
            for (n, b) in sp_seen.first.iter().chain(&sp_seen.inter) {
                assert_eq!(b[0], b'{', "{what}: plain chunk {n}");
            }
            no_leftovers(&po, &what);
            no_leftovers(&go, &what);
        }
    }

    // ------------------------------------------------------------------ item 3 --

    /// Damage to one compressed chunk before the merge: refused, never a shorter output.
    #[test]
    fn damaged_gz_chunk_fails_the_merge() {
        let lines = noisy_lines(3_000, 11);
        let mut failures = Vec::new();
        for fan_in in [2usize, 64] {
            for victim in [0usize, 7] {
                for kind in [
                    "truncate-half",
                    "truncate-to-10",
                    "truncate-to-2",
                    "truncate-to-1",
                    "truncate-to-0",
                    "drop-trailer",
                    "flip-crc",
                    "flip-mid",
                ] {
                    let what = format!("fan_in {fan_in} chunk {victim} {kind}");
                    let d = scratch("gzdamage");
                    let out = d.join("o.jsonl.gz");
                    std::fs::write(&out, "OLD\n").unwrap();
                    let mut sp = LineSpill::new(&out, 20_000).unwrap();
                    sp.set_fan_in(fan_in);
                    for l in &lines {
                        sp.add(l.clone(), 0).unwrap();
                    }
                    let dir = with_suffix(&out, ".chunks");
                    let mut files: Vec<_> = std::fs::read_dir(&dir)
                        .unwrap()
                        .flatten()
                        .map(|e| e.path())
                        .collect();
                    files.sort();
                    assert!(files.len() > victim, "{what}: {} chunks", files.len());
                    let p = &files[victim];
                    let mut b = std::fs::read(p).unwrap();
                    assert_eq!(&b[..2], &[0x1f, 0x8b], "{what}: a gz chunk");
                    let n = b.len();
                    match kind {
                        "truncate-half" => b.truncate(n / 2),
                        "truncate-to-10" => b.truncate(10),
                        "truncate-to-2" => b.truncate(2),
                        "truncate-to-1" => b.truncate(1),
                        "truncate-to-0" => b.clear(),
                        "drop-trailer" => b.truncate(n - 8),
                        "flip-crc" => b[n - 8] ^= 1,
                        "flip-mid" => b[n / 2] ^= 0xff,
                        _ => unreachable!(),
                    }
                    std::fs::write(p, &b).unwrap();
                    let r = sp.finish(&out, "H");
                    let shorter = std::fs::read(&out)
                        .ok()
                        .filter(|b| b != b"OLD\n")
                        .map(|b| gunzip(&b).len());
                    match &r {
                        Ok(_) => failures.push(format!(
                            "{what}: accepted ({:?} lines; output {:?} bytes)",
                            r, shorter
                        )),
                        Err(e) => println!("{what}: {e}"),
                    }
                    if std::fs::read(&out).unwrap() != b"OLD\n" {
                        failures.push(format!("{what}: the existing output changed"));
                    }
                    if with_suffix(&out, ".tmp").exists() || dir.exists() {
                        failures.push(format!("{what}: .tmp or .chunks left"));
                    }
                }
            }
        }
        assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    }

    /// A plain chunk emptied before the merge (the plain counterpart of `truncate-to-0`): a
    /// chunk is never written empty, so an empty one is damage and must not shorten the output.
    #[test]
    fn emptied_plain_chunk_fails_the_merge() {
        let lines = noisy_lines(3_000, 11);
        let d = scratch("plaindamage");
        let out = d.join("o.jsonl");
        std::fs::write(&out, "OLD\n").unwrap();
        let mut sp = LineSpill::new(&out, 20_000).unwrap();
        for l in &lines {
            sp.add(l.clone(), 0).unwrap();
        }
        let dir = with_suffix(&out, ".chunks");
        let mut files: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .collect();
        files.sort();
        std::fs::write(&files[3], b"").unwrap();
        let r = sp.finish(&out, "H");
        let now = std::fs::read_to_string(&out).unwrap();
        assert!(
            r.is_err(),
            "accepted: {r:?}, output {} lines",
            now.lines().count()
        );
        assert_eq!(now, "OLD\n");
    }

    // ----------------------------------------------------- item 1 at the export level --

    #[test]
    fn partitioned_gz_stream_export_gz_chunks_mid_run_and_identical_output() {
        let k = 10;
        for threads in [2usize, 4] {
            let d = scratch("gzexp");
            let (po, go, mo) = (d.join("p.jsonl"), d.join("g.jsonl.gz"), d.join("m.jsonl"));
            // Small chunks: hundreds of first-level chunks, so the default fan-in (64) merges
            // in an intermediate pass too.
            let run = |out: &Path| {
                let stop = Arc::new(AtomicBool::new(false));
                let h = sampler(with_suffix(out, ".chunks"), Arc::clone(&stop));
                let r = stream_run(
                    &cc(threads, 7),
                    seams(Some(100), None, None),
                    out,
                    move || bits(k),
                );
                stop.store(true, Ordering::Relaxed);
                (r, h.join().unwrap())
            };
            let (rp, seen_p) = run(&po);
            let (rg, seen_g) = run(&go);
            let rp = rp.unwrap();
            let rg = rg.unwrap();
            mem_run(&cc(threads, 4096), &mo, move || bits(k)).unwrap();
            let plain = std::fs::read(&po).unwrap();
            assert_eq!(
                plain,
                std::fs::read(&mo).unwrap(),
                "plain stream = in-memory"
            );
            let g = std::fs::read(&go).unwrap();
            assert_eq!(&g[..2], &[0x1f, 0x8b]);
            assert_eq!(
                gunzip(&g),
                plain,
                "threads {threads}: gz stream decompresses to the plain"
            );
            assert_eq!(
                (rg.spill_peak_bytes, rg.spill_chunks),
                (rp.spill_peak_bytes, rp.spill_chunks),
                "item 4"
            );
            assert!(
                rp.spill_chunks > 64,
                "{} chunks: no intermediate pass",
                rp.spill_chunks
            );
            println!(
                "threads {threads}: {} chunks; sampled gz {}+{}, plain {}+{}",
                rp.spill_chunks,
                seen_g.first.len(),
                seen_g.inter.len(),
                seen_p.first.len(),
                seen_p.inter.len()
            );
            assert!(!seen_g.first.is_empty(), "no gz chunk observed mid-run");
            for (n, b) in seen_g.first.iter().chain(&seen_g.inter) {
                assert_eq!(b, &[0x1f, 0x8b], "gz run chunk {n}");
            }
            for (n, b) in seen_p.first.iter().chain(&seen_p.inter) {
                assert_eq!(b[0], b'{', "plain run chunk {n}");
            }
            no_leftovers(&po, "plain");
            no_leftovers(&go, "gz");
        }
    }

    /// The sequential `--stream` (no chunk-size seam: one chunk at the end): a `.gz` output
    /// decompresses to the plain `--stream` and to the plain non-stream export.
    #[test]
    fn sequential_gz_stream_export_identical_output() {
        let k = 10;
        let d = scratch("gzseq");
        let scc = {
            let config = Config::builder()
                .with_cons_type(ConsType::Bag)
                .with_seed(0)
                .build();
            ConfBuilder::new()
                .config(config)
                .visible_threads(["v".to_owned()])
                .engine(Engine::Stateful)
                .index(IndexKind::Set)
                .build()
                .unwrap()
        };
        let run = |out: &Path, stream: bool| {
            export_with_store(
                &scc,
                move || bits(k),
                &header("ps"),
                out,
                ExportSeams::default(),
                None,
                false,
                stream,
            )
            .0
            .unwrap_or_else(|e| panic!("{}: {e}", out.display()));
        };
        let (pn, ps, gs, gn) = (
            d.join("pn.jsonl"),
            d.join("ps.jsonl"),
            d.join("gs.jsonl.gz"),
            d.join("gn.jsonl.gz"),
        );
        run(&pn, false);
        run(&ps, true);
        run(&gs, true);
        run(&gn, false);
        let plain = std::fs::read(&pn).unwrap();
        assert_eq!(std::fs::read(&ps).unwrap(), plain, "plain stream = plain");
        assert_eq!(gunzip(&std::fs::read(&gs).unwrap()), plain, "gz stream");
        assert_eq!(
            std::fs::read(&gs).unwrap(),
            std::fs::read(&gn).unwrap(),
            "gz stream bytes = gz non-stream bytes"
        );
        for p in [&ps, &gs] {
            no_leftovers(p, "seq");
        }
    }

    // ------------------------------------------- sequential --stream with a chunk seam --

    /// Sequential `--stream` with `ExportSeams::chunk_bytes` 100: one chunk per line (1024),
    /// more than the default fan-in (64), so an intermediate pass runs. gz chunks are seen as
    /// `1f 8b` mid-run, plain chunks as `{`; the outputs equal the plain non-stream export.
    #[test]
    fn sequential_stream_small_chunks_gz_and_plain() {
        let k = 10;
        let d = scratch("gzseq2");
        let scc = {
            let config = Config::builder()
                .with_cons_type(ConsType::Bag)
                .with_seed(0)
                .build();
            ConfBuilder::new()
                .config(config)
                .visible_threads(["v".to_owned()])
                .engine(Engine::Stateful)
                .index(IndexKind::Set)
                .build()
                .unwrap()
        };
        let run = |out: &Path, stream: bool, chunk: Option<usize>| {
            let s = ExportSeams {
                chunk_bytes: chunk,
                ..Default::default()
            };
            let stop = Arc::new(AtomicBool::new(false));
            let h = sampler(with_suffix(out, ".chunks"), Arc::clone(&stop));
            export_with_store(
                &scc,
                move || bits(k),
                &header("ps"),
                out,
                s,
                None,
                false,
                stream,
            )
            .0
            .unwrap_or_else(|e| panic!("{}: {e}", out.display()));
            stop.store(true, Ordering::Relaxed);
            h.join().unwrap()
        };
        let (pn, ps, gs) = (
            d.join("pn.jsonl"),
            d.join("ps.jsonl"),
            d.join("gs.jsonl.gz"),
        );
        run(&pn, false, None);
        let seen_p = run(&ps, true, Some(100));
        let seen_g = run(&gs, true, Some(100));
        let plain = std::fs::read(&pn).unwrap();
        assert_eq!(std::fs::read(&ps).unwrap(), plain, "plain stream = plain");
        assert_eq!(
            gunzip(&std::fs::read(&gs).unwrap()),
            plain,
            "gz stream = plain"
        );
        println!(
            "sequential: sampled gz {}+{}, plain {}+{}",
            seen_g.first.len(),
            seen_g.inter.len(),
            seen_p.first.len(),
            seen_p.inter.len()
        );
        assert!(
            seen_g.first.len() > 64,
            "gz: {} first-level chunks seen",
            seen_g.first.len()
        );
        assert!(!seen_g.inter.is_empty(), "gz: no intermediate pass seen");
        assert!(
            seen_p.first.len() > 64 && !seen_p.inter.is_empty(),
            "plain: {seen_p:?}"
        );
        for (n, b) in seen_g.first.iter().chain(&seen_g.inter) {
            assert_eq!(b, &[0x1f, 0x8b], "gz chunk {n}");
        }
        for (n, b) in seen_p.first.iter().chain(&seen_p.inter) {
            assert_eq!(b[0], b'{', "plain chunk {n}");
        }
        no_leftovers(&ps, "plain");
        no_leftovers(&gs, "gz");
    }

    // ------------------------------------------------------------- kind mismatch --

    fn gzip_bytes(b: &[u8]) -> Vec<u8> {
        use std::io::Write;
        let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::new(1));
        e.write_all(b).unwrap();
        e.finish().unwrap()
    }

    /// A chunk replaced by a valid chunk of the other kind (same sorted lines): refused, the
    /// existing output untouched, no `.tmp`/`.chunks` left. At fan-in 2 (intermediate pass) and
    /// 64 (final merge).
    #[test]
    fn chunk_of_the_other_kind_is_refused() {
        let lines = noisy_lines(3_000, 13);
        let mut failures = Vec::new();
        for gz_out in [true, false] {
            for fan_in in [2usize, 64] {
                for victim in [0usize, 5] {
                    let what = format!(
                        "{} output, fan_in {fan_in}, chunk {victim}",
                        if gz_out { "gz" } else { "plain" }
                    );
                    let d = scratch("kind");
                    let out = d.join(if gz_out { "o.jsonl.gz" } else { "o.jsonl" });
                    std::fs::write(&out, "OLD\n").unwrap();
                    let mut sp = LineSpill::new(&out, 20_000).unwrap();
                    sp.set_fan_in(fan_in);
                    for l in &lines {
                        sp.add(l.clone(), 0).unwrap();
                    }
                    let dir = with_suffix(&out, ".chunks");
                    let mut files: Vec<_> = std::fs::read_dir(&dir)
                        .unwrap()
                        .flatten()
                        .map(|e| e.path())
                        .collect();
                    files.sort();
                    let p = &files[victim];
                    let b = std::fs::read(p).unwrap();
                    let swapped = if gz_out {
                        assert_eq!(&b[..2], &[0x1f, 0x8b], "{what}");
                        gunzip(&b)
                    } else {
                        assert_eq!(b[0], b'{', "{what}");
                        gzip_bytes(&b)
                    };
                    // The replacement holds the same sorted lines, valid in its own kind.
                    assert!(!swapped.is_empty());
                    std::fs::write(p, &swapped).unwrap();
                    let r = sp.finish(&out, "H");
                    match &r {
                        Ok(n) => failures.push(format!("{what}: accepted ({n} lines)")),
                        Err(e) => println!("{what}: {e}"),
                    }
                    if std::fs::read(&out).unwrap() != b"OLD\n" {
                        failures.push(format!("{what}: the existing output changed"));
                    }
                    if with_suffix(&out, ".tmp").exists() || dir.exists() {
                        failures.push(format!("{what}: .tmp or .chunks left"));
                    }
                }
            }
        }
        assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    }

    // -------------------------------------------------------------- chunk lengths --

    /// A spill (gz or plain output) of `lines` with chunk 20 KB, and its first-level chunk files.
    fn filled(out: &Path, lines: &[String], fan_in: usize) -> (LineSpill, Vec<PathBuf>) {
        let mut sp = LineSpill::new(out, 20_000).unwrap();
        sp.set_fan_in(fan_in);
        for l in lines {
            sp.add(l.clone(), 0).unwrap();
        }
        let mut files: Vec<_> = std::fs::read_dir(with_suffix(out, ".chunks"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .collect();
        files.sort();
        (sp, files)
    }

    /// Rewrites chunk `p` (of kind `gz`) through `edit` on its decompressed text, re-encoding it
    /// as a valid chunk of the same kind.
    fn rewrite(p: &Path, gz: bool, edit: impl Fn(&str) -> String) {
        let b = std::fs::read(p).unwrap();
        let text = String::from_utf8(if gz { gunzip(&b) } else { b }).unwrap();
        let new = edit(&text);
        std::fs::write(
            p,
            if gz {
                gzip_bytes(new.as_bytes())
            } else {
                new.into_bytes()
            },
        )
        .unwrap();
    }

    /// Items 1, 2: a chunk cut at a line boundary, or with one extra sorted line, re-encoded
    /// as a valid chunk of its kind: refused, output untouched, nothing left.
    #[test]
    fn chunk_cut_at_a_line_boundary_or_extended_is_refused() {
        let lines = noisy_lines(3_000, 17);
        let mut failures = Vec::new();
        for gz in [true, false] {
            for fan_in in [2usize, 64] {
                for kind in [
                    "keep-first-3",
                    "keep-all-but-last",
                    "keep-first-1",
                    "append-greater",
                    "prepend-smaller",
                ] {
                    let what =
                        format!("{} fan_in {fan_in} {kind}", if gz { "gz" } else { "plain" });
                    let d = scratch("lenchk");
                    let out = d.join(if gz { "o.jsonl.gz" } else { "o.jsonl" });
                    std::fs::write(&out, "OLD\n").unwrap();
                    let (sp, files) = filled(&out, &lines, fan_in);
                    rewrite(&files[4], gz, |t| {
                        let ls: Vec<&str> = t.lines().collect();
                        let keep =
                            |k: usize| ls[..k].iter().map(|l| format!("{l}\n")).collect::<String>();
                        match kind {
                            "keep-first-3" => keep(3),
                            "keep-all-but-last" => keep(ls.len() - 1),
                            "keep-first-1" => keep(1),
                            // `~` sorts after `{`: still a sorted chunk.
                            "append-greater" => format!("{t}~extra\n"),
                            "prepend-smaller" => format!("!extra\n{t}"),
                            _ => unreachable!(),
                        }
                    });
                    let r = sp.finish(&out, "H");
                    match &r {
                        Ok(n) => failures.push(format!("{what}: accepted ({n} lines)")),
                        Err(e) => println!("{what}: {e}"),
                    }
                    if std::fs::read(&out).unwrap() != b"OLD\n" {
                        failures.push(format!("{what}: the existing output changed"));
                    }
                    if with_suffix(&out, ".tmp").exists() || with_suffix(&out, ".chunks").exists() {
                        failures.push(format!("{what}: .tmp or .chunks left"));
                    }
                }
            }
        }
        assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    }

    /// The documented limit, probed (not asserted): a chunk with one line replaced by another of
    /// the same length (sorted kept), re-encoded validly. Counts match; the doc says a plain
    /// chunk altered in place is not detected, and a compressed chunk's in-place change is
    /// caught by the CRC; a re-encoded one is neither in place nor CRC-detectable.
    #[test]
    fn probe_same_length_line_replaced() {
        let lines = noisy_lines(3_000, 19);
        for gz in [true, false] {
            let d = scratch("samelen");
            let out = d.join(if gz { "o.jsonl.gz" } else { "o.jsonl" });
            let (sp, files) = filled(&out, &lines, 64);
            rewrite(&files[2], gz, |t| {
                let mut ls: Vec<String> = t.lines().map(str::to_owned).collect();
                // Change the last hex digit of the middle line's payload (`"}` ends every line).
                let m = ls.len() / 2;
                let l = &mut ls[m];
                let i = l.len() - 3;
                let c = if &l[i..i + 1] == "0" { "1" } else { "0" };
                l.replace_range(i..i + 1, c);
                ls.sort();
                ls.iter().map(|l| format!("{l}\n")).collect()
            });
            let r = sp.finish(&out, "H");
            println!(
                "PROBE same-length replacement, {}: {:?}",
                if gz { "gz (re-encoded)" } else { "plain" },
                r
            );
        }
    }

    // ------------------------------------------------------------ review gaps --

    /// A `.gz` spill with no lines: header-only output that decompresses to the plain one.
    #[test]
    fn empty_gz_spill_is_a_header_only_gzip() {
        let d = scratch("emptygz");
        let (po, go) = (d.join("p.jsonl"), d.join("g.jsonl.gz"));
        assert_eq!(LineSpill::new(&po, 1).unwrap().finish(&po, "H").unwrap(), 0);
        assert_eq!(LineSpill::new(&go, 1).unwrap().finish(&go, "H").unwrap(), 0);
        assert_eq!(std::fs::read(&po).unwrap(), b"H\n");
        let g = std::fs::read(&go).unwrap();
        assert_eq!(&g[..2], &[0x1f, 0x8b]);
        assert_eq!(gunzip(&g), b"H\n");
        no_leftovers(&po, "plain");
        no_leftovers(&go, "gz");
        // And through the export: `--only-blocked` of a program that never blocks.
        let scc = {
            let config = Config::builder()
                .with_cons_type(ConsType::Bag)
                .with_seed(0)
                .build();
            ConfBuilder::new()
                .config(config)
                .visible_threads(["v".to_owned()])
                .engine(Engine::Stateful)
                .index(IndexKind::Set)
                .build()
                .unwrap()
        };
        let run = |out: &Path, stream: bool| {
            let s = ExportSeams {
                chunk_bytes: Some(1),
                ..Default::default()
            };
            export_with_store(&scc, || bits(3), &header("ps"), out, s, None, true, stream)
                .0
                .unwrap_or_else(|e| panic!("{}: {e}", out.display()));
        };
        let (pe, ge) = (d.join("pe.jsonl"), d.join("ge.jsonl.gz"));
        run(&pe, false);
        run(&ge, true);
        let plain = std::fs::read(&pe).unwrap();
        assert_eq!(
            plain.iter().filter(|&&b| b == b'\n').count(),
            1,
            "header only"
        );
        assert_eq!(gunzip(&std::fs::read(&ge).unwrap()), plain);
        no_leftovers(&ge, "gz export");
    }

    /// Raw `\r` in lines survive a gz spill byte-identically (several chunks, an intermediate pass).
    #[test]
    fn raw_carriage_returns_survive_a_gz_spill() {
        for (chunk, fan_in) in [(1usize, 2usize), (1, 64), (CHUNK_BYTES_BIG, 64)] {
            let d = scratch("crgz");
            let out = d.join("o.jsonl.gz");
            let mut sp = LineSpill::new(&out, chunk).unwrap();
            sp.set_fan_in(fan_in);
            let lines = ["x\r", "x", "\r", "\r\r", "a\rb", "y\r", "z"];
            for l in lines {
                assert_eq!(
                    sp.add(l.to_owned(), 0).unwrap(),
                    crate::conformance::line_spill::Added::New
                );
            }
            assert_eq!(sp.finish(&out, "H").unwrap(), lines.len());
            let mut want: Vec<&str> = lines.to_vec();
            want.sort();
            let text = format!("H\n{}\n", want.join("\n"));
            assert_eq!(
                gunzip(&std::fs::read(&out).unwrap()),
                text.into_bytes(),
                "chunk {chunk} fan_in {fan_in}"
            );
            no_leftovers(&out, "cr");
        }
    }

    const CHUNK_BYTES_BIG: usize = 1 << 20;
}

/// The export progress line's tests: declared here, in a test file.
#[path = "export_progress_tests.rs"]
mod export_progress_tests;

/// `DBG_CACHE`: declared here, in a test file, so the tests need no
/// edit of interchange.rs; they use crate-visible items only.
#[path = "dbg_cache_tests.rs"]
mod dbg_cache_tests;
