//! The sequential export's progress line, tested from the doc comment of
//! `export_progress` and the item text, not from the code's output.
//!
//! Contract: every `every` completions (`progress_report` usize::MAX: never; 0:
//! `EXPORT_PROGRESS_EVERY` = 1 000 000; n: n) the sequential export prints to stderr
//! - `--stream`: `export: N completions, D distinct lines (K deferred), B line bytes spilled`,
//!   D = the spill's lines + the deferred (thread-name) lines, B = Σ (len + 1) of the lines
//!   spilled so far;
//! - in memory: `export: N completions, D distinct summaries`.
//!
//! N counts every completion (blocked ones, and those `--only-blocked` drops). The file and the
//! statistics do not change.
//!
//! The lines go to stderr through `eprintln!`, which libtest captures per thread, so each
//! scenario runs in a child process (this test binary, `child`, selected by `PROG_CASE`) and
//! the parent reads its stderr.
//!
//! Programs (hand-derived):
//! - `bits`: `v` sends itself 6 nondet bits (`u32`): 64 completions, 64 distinct lines, all of
//!   one length L (each bit one digit), no thread names.
//! - `tid`: `v` sends itself its own `ThreadId`, then 6 bits: 64 lines, every one deferred.
//! - `half`: `v` sends itself, by nondet, its `ThreadId` or `7u32`, then 5 bits: 64 lines, 32
//!   deferred; the 32 plain lines are of one length.
//! - `dup`: `bits` plus an invisible thread making one nondet choice: 128 completions, 64
//!   lines (each line twice).
//! - `blk`: `v` sends itself 5 bits; `b` receives once from `v` only when the first bit is
//!   1, else blocks forever: 32 completions, 16 of them blocked (16 + 16 distinct lines).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::conformance::config::{ConfBuilder, ConfConfig, Engine, IndexKind};
use crate::conformance::export_p::{export_partitioned_with, ExportPSeams};
use crate::conformance::interchange::{export_with_store, ExportSeams};
use crate::conformance::interchange_default_tests::{header, named};
use crate::{Config, ConsType};

fn scratch(name: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let d = std::env::temp_dir().join(format!(
        "eprog-{}-{name}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn send_bits(k: usize) {
    let me = crate::thread::current().id();
    for _ in 0..k {
        crate::send_msg(me, crate::nondet() as u32);
    }
}

fn program(name: &str) -> fn() {
    match name {
        "bits" => || {
            named("v", || send_bits(6)).join().unwrap();
        },
        "tid" => || {
            named("v", || {
                let me = crate::thread::current().id();
                crate::send_msg(me, me);
                send_bits(6);
            })
            .join()
            .unwrap();
        },
        "half" => || {
            named("v", || {
                let me = crate::thread::current().id();
                if crate::nondet() {
                    crate::send_msg(me, me);
                } else {
                    crate::send_msg(me, 7u32);
                }
                send_bits(5);
            })
            .join()
            .unwrap();
        },
        "dup" => || {
            named("h", || {
                let _ = crate::nondet();
            })
            .join()
            .unwrap();
            named("v", || send_bits(6)).join().unwrap();
        },
        "blk" => || {
            let b = named("b", || {
                let _: u32 = crate::recv_msg_block();
            });
            let tb = b.thread().id();
            named("v", move || {
                let me = crate::thread::current().id();
                let first = crate::nondet();
                crate::send_msg(me, first as u32);
                if first {
                    crate::send_msg(tb, 1u32);
                }
                for _ in 0..4 {
                    crate::send_msg(me, crate::nondet() as u32);
                }
            });
        },
        other => panic!("no program {other}"),
    }
}

fn cc(every: usize, visible: &[&str], threads: usize) -> ConfConfig {
    let config = Config::builder()
        .with_cons_type(ConsType::Bag)
        .with_seed(0)
        .with_progress_report(every)
        .build();
    let mut b = ConfBuilder::new()
        .config(config)
        .visible_threads(visible.iter().map(|s| (*s).to_owned()))
        .payload_names(
            ["v"]
                .into_iter()
                .filter(|n| !visible.contains(n))
                .map(str::to_owned),
        )
        .index(IndexKind::Set);
    b = if threads > 1 {
        b.engine(Engine::SverifyP).threads(threads)
    } else {
        b.engine(Engine::Stateful)
    };
    b.build().expect("a configuration")
}

fn visible_of(p: &str) -> Vec<&'static str> {
    if p == "blk" {
        vec!["b", "v"]
    } else {
        vec!["v"]
    }
}

/// The child's part: one export as `PROG_CASE` = `prog;every;mode;only_blocked;threads`
/// (mode: stream, mem, graphs) to `PROG_OUT`; the stats' Debug to `PROG_OUT.stats`.
#[test]
fn child() {
    let Ok(case) = std::env::var("PROG_CASE") else {
        return;
    };
    let out = PathBuf::from(std::env::var("PROG_OUT").unwrap());
    let f: Vec<&str> = case.split(';').collect();
    let (prog, every, mode, ob, threads): (&str, usize, &str, bool, usize) = (
        f[0],
        f[1].parse().unwrap(),
        f[2],
        f[3] == "1",
        f[4].parse().unwrap(),
    );
    let vis = visible_of(prog);
    let c = cc(every, &vis, threads);
    let p = program(prog);
    let stats = if threads > 1 {
        export_partitioned_with(&c, p, &header("ep"), &out, ExportPSeams::default())
            .map(|r| {
                format!(
                    "{} {} {}",
                    r.stats.lines, r.stats.graphs_complete, r.stats.graphs_blocked
                )
            })
            .map_err(|e| e.to_string())
    } else {
        let store = (mode == "graphs").then(|| crate::conformance::witness_graph::GraphStoreOpts {
            path: PathBuf::from(format!("{}.graphs.jsonl", out.display())),
            limit: None,
            run: crate::conformance::witness_graph::RunIdentity::of_process(
                "spec",
                &[],
                "bag",
                Some(0),
                None,
            ),
        });
        export_with_store(
            &c,
            p,
            &header("ep"),
            &out,
            ExportSeams::default(),
            store,
            ob,
            mode == "stream",
        )
        .0
        .map(|s| format!("{} {} {}", s.lines, s.graphs_complete, s.graphs_blocked))
        .map_err(|e| e.to_string())
    };
    std::fs::write(with(&out, ".stats"), format!("{stats:?}")).unwrap();
}

fn with(p: &Path, s: &str) -> PathBuf {
    let mut o = p.as_os_str().to_owned();
    o.push(s);
    PathBuf::from(o)
}

/// Runs a case in a child: (the `export:` lines of its stderr, the file's bytes, the stats).
fn run(
    prog: &str,
    every: usize,
    mode: &str,
    only_blocked: bool,
    threads: usize,
) -> (Vec<String>, Vec<u8>, String) {
    let d = scratch(prog);
    let out = d.join("o.jsonl");
    let case = format!("{prog};{every};{mode};{};{threads}", only_blocked as u8);
    let o = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "conformance::export_p_stream_tests::export_progress_tests::child",
            "--nocapture",
            "--test-threads",
            "1",
        ])
        .env("PROG_CASE", &case)
        .env("PROG_OUT", &out)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(
        o.status.success(),
        "{case}: child failed\n{err}\n{}",
        String::from_utf8_lossy(&o.stdout)
    );
    let lines: Vec<String> = err
        .lines()
        .filter(|l| l.starts_with("export: "))
        .map(str::to_owned)
        .collect();
    let file = std::fs::read(&out).unwrap_or_default();
    let stats = std::fs::read_to_string(with(&out, ".stats")).unwrap_or_default();
    println!("{case}: {} progress lines; stats {stats}", lines.len());
    (lines, file, stats)
}

/// `(N, D, K, B)` of a stream line; panics on any other shape.
fn parse_stream(l: &str) -> (usize, usize, usize, u64) {
    let r = l
        .strip_prefix("export: ")
        .and_then(|r| r.strip_suffix(" line bytes spilled"))
        .unwrap_or_else(|| panic!("not a stream line: {l}"));
    let (n, r) = r.split_once(" completions, ").unwrap();
    let (dd, r) = r.split_once(" distinct lines (").unwrap();
    let (k, b) = r.split_once(" deferred), ").unwrap();
    (
        n.parse().unwrap(),
        dd.parse().unwrap(),
        k.parse().unwrap(),
        b.parse().unwrap(),
    )
}

/// `(N, D)` of an in-memory line.
fn parse_mem(l: &str) -> (usize, usize) {
    let r = l
        .strip_prefix("export: ")
        .and_then(|r| r.strip_suffix(" distinct summaries"))
        .unwrap_or_else(|| panic!("not an in-memory line: {l}"));
    let (n, d) = r.split_once(" completions, ").unwrap();
    (n.parse().unwrap(), d.parse().unwrap())
}

fn lens(file: &[u8]) -> Vec<usize> {
    String::from_utf8_lossy(file)
        .lines()
        .skip(1)
        .map(str::len)
        .collect()
}

// ------------------------------------------------------------------ tests --

/// `bits`, stream, every 8: lines at 8, 16, …, 64; D = N (all distinct); K = 0; B = N (L + 1).
#[test]
fn stream_counts_and_bytes() {
    let (lines, file, stats) = run("bits", 8, "stream", false, 1);
    let l = lens(&file);
    assert_eq!(l.len(), 64);
    assert!(l.iter().all(|&x| x == l[0]), "one line length");
    let want: Vec<(usize, usize, usize, u64)> = (1..=8)
        .map(|i| (8 * i, 8 * i, 0, (8 * i * (l[0] + 1)) as u64))
        .collect();
    let got: Vec<_> = lines.iter().map(|x| parse_stream(x)).collect();
    assert_eq!(got, want);
    assert!(stats.contains("64 64 0"), "{stats}");
}

/// In memory: `export: N completions, D distinct summaries`, D = N.
#[test]
fn in_memory_counts() {
    for mode in ["mem", "graphs"] {
        let (lines, _, _) = run("bits", 16, mode, false, 1);
        let got: Vec<_> = lines.iter().map(|x| parse_mem(x)).collect();
        assert_eq!(got, vec![(16, 16), (32, 32), (48, 48), (64, 64)], "{mode}");
    }
}

/// Every line deferred (`tid`): D = K = N, B = 0.
#[test]
fn deferred_lines() {
    let (lines, file, _) = run("tid", 16, "stream", false, 1);
    assert_eq!(lens(&file).len(), 64);
    let got: Vec<_> = lines.iter().map(|x| parse_stream(x)).collect();
    assert_eq!(
        got,
        vec![
            (16, 16, 16, 0),
            (32, 32, 32, 0),
            (48, 48, 48, 0),
            (64, 64, 64, 0)
        ]
    );
}

/// `half`: D = N throughout; B = (D − K)(L + 1) for the plain lines' length L; at the end K = 32.
#[test]
fn half_deferred() {
    let (lines, file, _) = run("half", 4, "stream", false, 1);
    let text = String::from_utf8_lossy(&file).into_owned();
    let plain: Vec<usize> = text
        .lines()
        .skip(1)
        .filter(|l| !l.contains("\"v\"]") && l.contains("{\"s\":7}"))
        .map(str::len)
        .collect();
    assert_eq!(plain.len(), 32, "plain lines");
    assert!(plain.iter().all(|&x| x == plain[0]));
    let got: Vec<_> = lines.iter().map(|x| parse_stream(x)).collect();
    assert_eq!(got.len(), 16);
    for (i, (n, d, k, b)) in got.iter().enumerate() {
        assert_eq!(*n, 4 * (i + 1));
        assert_eq!(*d, *n, "all lines distinct");
        assert_eq!(
            *b,
            ((d - k) * (plain[0] + 1)) as u64,
            "bytes of the spilled lines at {n}"
        );
    }
    assert_eq!(got.last().unwrap().2, 32, "32 deferred at the end");
    let ks: Vec<usize> = got.iter().map(|g| g.2).collect();
    assert!(ks.windows(2).all(|w| w[0] <= w[1]), "K never decreases");
}

/// `dup`: 128 completions, 64 lines: D ≤ N, never decreasing, 64 at the end; B = D (L + 1).
#[test]
fn duplicate_lines() {
    let (lines, file, stats) = run("dup", 16, "stream", false, 1);
    let l = lens(&file);
    assert_eq!(l.len(), 64);
    let got: Vec<_> = lines.iter().map(|x| parse_stream(x)).collect();
    assert_eq!(
        got.iter().map(|g| g.0).collect::<Vec<_>>(),
        (1..=8).map(|i| 16 * i).collect::<Vec<_>>()
    );
    for (n, d, k, b) in &got {
        assert!(d <= n && *k == 0);
        assert_eq!(*b, (d * (l[0] + 1)) as u64);
    }
    assert!(got.windows(2).all(|w| w[0].1 <= w[1].1));
    assert_eq!(got.last().unwrap().1, 64);
    assert!(stats.contains("64 128 0"), "{stats}");
}

/// Blocked completions count; `--only-blocked`'s dropped completions count too.
#[test]
fn blocked_and_only_blocked() {
    let (all, f_all, s_all) = run("blk", 4, "stream", false, 1);
    let (ob, f_ob, s_ob) = run("blk", 4, "stream", true, 1);
    let (obm, _, _) = run("blk", 4, "mem", true, 1);
    assert!(s_all.contains("32 16 16"), "{s_all}");
    assert!(s_ob.contains("16 16 16"), "{s_ob}");
    let a: Vec<_> = all.iter().map(|x| parse_stream(x)).collect();
    let o: Vec<_> = ob.iter().map(|x| parse_stream(x)).collect();
    // N runs over every completion in both: 4, 8, …, 32.
    let ns: Vec<usize> = (1..=8).map(|i| 4 * i).collect();
    assert_eq!(a.iter().map(|g| g.0).collect::<Vec<_>>(), ns);
    assert_eq!(o.iter().map(|g| g.0).collect::<Vec<_>>(), ns);
    assert_eq!(obm.iter().map(|x| parse_mem(x).0).collect::<Vec<_>>(), ns);
    assert_eq!(a.last().unwrap().1, 32);
    assert_eq!(o.last().unwrap().1, 16, "only the blocked lines");
    let lo = lens(&f_ob);
    assert_eq!(lo.len(), 16);
    let blocked_bytes: u64 = lo.iter().map(|&x| (x + 1) as u64).sum();
    assert_eq!(o.last().unwrap().3, blocked_bytes);
    assert_eq!(
        a.last().unwrap().3,
        lens(&f_all).iter().map(|&x| (x + 1) as u64).sum::<u64>()
    );
}

/// Off (`usize::MAX`), the default (0 → every 1 000 000, above 64), and an interval above the
/// run's completions: no line. The partitioned export prints none (sequential only).
#[test]
fn no_line_when_off_or_below_the_interval() {
    for every in [usize::MAX, 0, 65, 1000] {
        for mode in ["stream", "mem"] {
            let (lines, _, _) = run("bits", every, mode, false, 1);
            assert!(lines.is_empty(), "every {every} {mode}: {lines:?}");
        }
    }
    let (lines, _, _) = run("bits", 1, "mem", false, 2);
    assert!(lines.is_empty(), "partitioned: {lines:?}");
    // every 64: exactly one line, at the last completion.
    let (lines, _, _) = run("bits", 64, "stream", false, 1);
    assert_eq!(lines.len(), 1);
    assert_eq!(parse_stream(&lines[0]).0, 64);
}

/// The file and the statistics are the same with and without progress lines.
#[test]
fn files_identical_with_and_without_progress() {
    for (prog, ob) in [
        ("bits", false),
        ("half", false),
        ("blk", true),
        ("dup", false),
    ] {
        for mode in ["stream", "mem"] {
            let (l1, f1, s1) = run(prog, 1, mode, ob, 1);
            let (l0, f0, s0) = run(prog, usize::MAX, mode, ob, 1);
            assert!(!l1.is_empty() && l0.is_empty(), "{prog} {mode}");
            assert_eq!(f1, f0, "{prog} {mode}: the file");
            assert_eq!(s1, s0, "{prog} {mode}: the stats");
        }
    }
}

/// The interval mapping: `usize::MAX` off (0), `0` the default
/// `EXPORT_PROGRESS_EVERY` = 1 000 000, any other n itself.
#[test]
fn interval_mapping_is_pinned() {
    use crate::conformance::interchange::{export_progress_interval, EXPORT_PROGRESS_EVERY};
    assert_eq!(EXPORT_PROGRESS_EVERY, 1_000_000);
    assert_eq!(export_progress_interval(usize::MAX), 0, "off");
    assert_eq!(export_progress_interval(0), 1_000_000, "the default");
    for n in [
        1usize,
        2,
        7,
        64,
        999_999,
        1_000_000,
        1_000_001,
        usize::MAX - 1,
    ] {
        assert_eq!(export_progress_interval(n), n, "{n}");
    }
}
