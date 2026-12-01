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
    let mut s = ExportPSeams::default();
    s.chunk_bytes = chunk;
    s.spill_fail_at = fail_at;
    s.cancel_at = cancel_at;
    s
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
