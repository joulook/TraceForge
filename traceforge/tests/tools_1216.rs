//! Developer tests for land/tools-1216: `--quiet` (f375b2c), the export diagnostics
//! `--observe`, `--diag-cone`, `--diag-graph`, `--diag-set` (ca9462e), `TRACEFORGE_TASK_LOG`
//! (3487aba) and `TRACEFORGE_HANDOUT=old` (0f83b10).
//!
//! Every tool lives in process-wide state, so every run here is a child process of this test
//! binary (`child_entry`), with `TRACEFORGE_TASK_LOG` and `TRACEFORGE_HANDOUT` removed from its
//! environment unless the test sets them. The child writes the CLI text to a file; its stdout
//! (per-task lines, split lines) and stderr (`diag:` lines, panics) are captured separately.
//!
//! Programs (hand-derived counts; the partitioned runs pass the warmup of 100 and split):
//! - `bits10`: `v` sends itself 10 tossed bits: 1024 graphs, forward revisits only.
//! - `recv`: three senders send `v` one tossed bit each; `v` receives three then tosses 5 bits
//!   to itself: 3! x 2^3 x 2^5 = 1536 graphs (backward revisits).
//! - `hid`: `v` (visible) sends itself 7 tossed bits; `h` (invisible) sends itself 2 tossed
//!   bits, then receives one message: 2^7 x 2^2 = 512 graphs, 9 tosses and 1 receive of `h`
//!   in each. Visible `v` only: 128 distinct visible behaviours; with `h` observed, 512.
//!   No event of `h` is in the porf-past of `v`'s events, so the cone has 128 forms.
//! - `boom`: `v` sends itself 7 tossed bits and panics (`user-boom-1216`) when all are set.
mod wg_common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;
use std::sync::Arc;

use traceforge::program::{run_cli, Program};
use wg_common::{me, named, scratch};

const BOOM: &str = "user-boom-1216";

fn body(variant: &str) {
    match variant {
        "bits10" => {
            named("v", || {
                for _ in 0..10 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
            });
        }
        "recv" => {
            let v = named("v", || {
                for _ in 0..3 {
                    let _: u32 = traceforge::recv_msg_block();
                }
                for _ in 0..5 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
            });
            let tv = v.thread().id();
            for i in 0..3u32 {
                named(&format!("s{i}"), move || {
                    let b = traceforge::nondet() as u32;
                    traceforge::send_msg(tv, 10 * i + b);
                });
            }
        }
        "hid" => {
            named("v", || {
                for _ in 0..7 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
            });
            named("h", || {
                for _ in 0..2 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
                let _: u32 = traceforge::recv_msg_block();
            });
        }
        "boom" => {
            named("v", || {
                let mut n = 0;
                for _ in 0..7 {
                    let b = traceforge::nondet();
                    n += b as u32;
                    traceforge::send_msg(me(), b as u32);
                }
                if n == 7 {
                    panic!("{BOOM}");
                }
            });
        }
        "ghost" => {
            let v = named("v", || {
                for _ in 0..2 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
                let _: u32 = traceforge::recv_msg_block();
            });
            let tv = v.thread().id();
            named("h", move || {
                if traceforge::nondet() {
                    traceforge::send_msg(traceforge::thread::construct_thread_id(99), 1u32);
                }
                traceforge::send_msg(tv, 7u32);
            });
        }
        other => panic!("unknown variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("recv") => &["s0", "s1", "s2", "v"],
        _ => &["v"],
    };
    v.iter().map(|s| s.to_string()).collect()
}

fn program() -> Program<'static> {
    Program {
        visible: &visible,
        spec: &|a| {
            let v = a.first().cloned().unwrap_or_default();
            Arc::new(move || body(&v))
        },
        imp: &|a| {
            let v = a.first().cloned().unwrap_or_default();
            Arc::new(move || body(&v))
        },
    }
}

const CHILD: &str = "T1216_CHILD_ARGS";

/// Runs in a child process only: the CLI on `T1216_CHILD_ARGS`, its text to `T1216_OUT`.
#[test]
fn child_entry() {
    let Ok(args) = std::env::var(CHILD) else {
        return;
    };
    let args: Vec<String> = args.split('\u{1f}').map(str::to_owned).collect();
    let (text, code) = run_cli(&program(), &args);
    std::fs::write(std::env::var("T1216_OUT").unwrap(), text).unwrap();
    std::process::exit(code.into());
}

struct Run {
    text: String,
    stdout: String,
    stderr: String,
    code: i32,
}

/// One CLI run in a child process, with `env` set and the two tool variables otherwise unset.
/// Its working directory is `dir`, so a file it writes at a relative path lands there (the
/// task-log default-off test lists `dir`).
fn run(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Run {
    let out_file = dir.join(format!("cli-{}.txt", NEXT.fetch_add(1, Relaxed)));
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args([
        "--exact",
        "child_entry",
        "--nocapture",
        "--test-threads",
        "1",
    ])
    .current_dir(dir)
    .env(CHILD, args.join("\u{1f}"))
    .env("T1216_OUT", &out_file)
    .env_remove("TRACEFORGE_TASK_LOG")
    .env_remove("TRACEFORGE_HANDOUT");
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().unwrap();
    let r = Run {
        text: std::fs::read_to_string(&out_file).unwrap_or_default(),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        code: out.status.code().unwrap_or(-1),
    };
    let _ = std::fs::remove_file(&out_file);
    println!(
        "run {args:?} env {env:?}: exit {}\n--- text\n{}--- stdout\n{}--- stderr\n{}---",
        r.code, r.text, r.stdout, r.stderr
    );
    r
}

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static NEXT: AtomicUsize = AtomicUsize::new(0);

/// `export spec` of `variant` to a fresh file: the run and the summary file's bytes.
fn export(
    dir: &Path,
    variant: &str,
    threads: &str,
    extra: &[&str],
    env: &[(&str, &str)],
) -> (Run, Vec<u8>) {
    let out = dir.join(format!("summary-{}.jsonl", NEXT.fetch_add(1, Relaxed)));
    let mut a = vec![
        "export",
        "spec",
        "--out",
        out.to_str().unwrap(),
        "--threads",
        threads,
    ];
    a.extend_from_slice(extra);
    a.extend_from_slice(&["--", variant]);
    let r = run(dir, &a, env);
    let bytes = std::fs::read(&out).unwrap_or_default();
    let _ = std::fs::remove_file(&out);
    (r, bytes)
}

/// The CLI text with the timing and memory values masked (`*_ms`, `*_kb`) and the output path
/// replaced, so two runs of the same exploration compare equal.
fn masked(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let mut words = Vec::new();
        let mut mask_next = false;
        for w in line.split(' ') {
            if mask_next {
                words.push("#".to_owned());
                mask_next = false;
                continue;
            }
            let key = w.trim_end_matches([':', '=']).trim_matches('"');
            let timed = |k: &str| k.ends_with("_ms") || k.ends_with("_kb") || k.ends_with("_s");
            if let Some((k, _)) = w.split_once('=') {
                if timed(k.trim_matches('"')) {
                    words.push(format!("{k}=#"));
                    continue;
                }
            }
            if let Some((k, _)) = w.split_once("\":") {
                if timed(k.trim_matches('"')) {
                    words.push(format!("{k}\":#"));
                    continue;
                }
            }
            if timed(key) && w != key {
                mask_next = true;
            }
            if w.contains("summary-") && w.ends_with(".jsonl") {
                words.push("<out>".to_owned());
                continue;
            }
            words.push(w.to_owned());
        }
        out.push_str(&words.join(" "));
        out.push('\n');
    }
    out
}

fn has_task_lines(stdout: &str) -> bool {
    stdout.lines().any(|l| l.starts_with("  root: "))
        || stdout
            .lines()
            .any(|l| l.starts_with("  rt") && l.contains(" execs"))
}

/// A task's split line, `  rtN: split K items (R revisits), batch_size=B`. The run's header lines
/// (`RevisitQueueRayon: root seeded …`, printed once after the warmup) are not split lines.
fn is_split_line(l: &str) -> bool {
    l.starts_with("  rt") && l.contains(": split ") && l.contains(" revisits)")
}

fn has_stop_line(stdout: &str) -> bool {
    stdout.contains("Stopping exploration because max_iterations was reached.")
}

fn diag_lines(stderr: &str) -> Vec<String> {
    stderr
        .lines()
        .filter(|l| l.starts_with("diag:"))
        .map(str::to_owned)
        .collect()
}

// ---------------------------------------------------------------------------------------------
// --quiet
// ---------------------------------------------------------------------------------------------

/// Off by default: the partitioned export prints the per-task and stop lines (the non-vacuity
/// side of `quiet_hides_task_lines_keeps_summary_and_text`), and no `diag:` line.
#[test]
fn quiet_off_by_default_prints_task_lines() {
    let d = scratch();
    let (r, bytes) = export(&d, "recv", "4", &[], &[]);
    assert_eq!(r.code, 0);
    assert!(!bytes.is_empty());
    assert!(
        has_task_lines(&r.stdout),
        "no root:/rtN: line without --quiet"
    );
    assert!(
        has_stop_line(&r.stdout),
        "no max_iterations line without --quiet"
    );
    assert!(diag_lines(&r.stderr).is_empty());
    let _ = std::fs::remove_dir_all(&d);
}

/// `--quiet` on the partitioned and the sequential export: no per-task, split or stop line on
/// stdout; the summary bytes and the CLI text (statistics and measurements block, timings
/// masked) are those of the run without it.
#[test]
fn quiet_hides_task_lines_keeps_summary_and_text() {
    let d = scratch();
    for threads in ["1", "4"] {
        let (loud, loud_bytes) = export(&d, "recv", threads, &[], &[]);
        let (quiet, quiet_bytes) = export(&d, "recv", threads, &["--quiet"], &[]);
        assert_eq!(quiet.code, 0, "--threads {threads}");
        assert!(loud_bytes.len() > 100);
        assert!(
            quiet_bytes == loud_bytes,
            "--threads {threads}: summary bytes differ"
        );
        assert_eq!(
            masked(&quiet.text),
            masked(&loud.text),
            "--threads {threads}: CLI text"
        );
        assert!(quiet.text.contains("from 1536 graphs"), "{}", quiet.text);
        assert!(
            !has_task_lines(&quiet.stdout),
            "--threads {threads}: a task line under --quiet"
        );
        assert!(
            !has_stop_line(&quiet.stdout),
            "--threads {threads}: a stop line under --quiet"
        );
        assert!(
            !quiet.stdout.lines().any(is_split_line),
            "--threads {threads}: a split line under --quiet"
        );
        if threads == "4" {
            assert!(has_task_lines(&loud.stdout) && has_stop_line(&loud.stdout));
            assert!(
                loud.stdout.lines().any(is_split_line),
                "no split line without --quiet (the split check is vacuous)"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// `online --quiet`: the same verdict text (timings masked) as without it, and no task or stop
/// line. The stop line is reached at one thread with `--budget`.
#[test]
fn quiet_online_hides_task_lines_keeps_text() {
    let d = scratch();
    let spec = d.join("spec.jsonl");
    let (r, _) = {
        let a = [
            "export",
            "spec",
            "--out",
            spec.to_str().unwrap(),
            "--",
            "recv",
        ];
        (run(&d, &a, &[]), ())
    };
    assert_eq!(r.code, 0);
    let s = spec.to_str().unwrap();
    // (arguments, exit code, verdict line, lookups line): the full run conforms (all 1536
    // executions found); the budget of 150 stops the run early, a partial verdict.
    let cases: [(&[&str], i32, &str, &str); 2] = [
        (
            &["online", "--spec", s, "--threads", "4", "--", "recv"],
            0,
            "verdict:    conforms",
            "lookups:    1536 (1536 found, 0 signature misses, 0 not found)",
        ),
        (
            &["online", "--spec", s, "--budget", "150", "--", "recv"],
            3,
            "verdict:    partial",
            "lookups:    150 (150 found, 0 signature misses, 0 not found)",
        ),
    ];
    for (a, code, verdict, lookups) in cases {
        let loud = run(&d, a, &[]);
        let mut qa = a.to_vec();
        qa.insert(1, "--quiet");
        let quiet = run(&d, &qa, &[]);
        for (side, r) in [("loud", &loud), ("quiet", &quiet)] {
            assert_eq!(r.code, code, "{a:?} {side}: exit code");
            assert!(
                r.text.lines().any(|l| l == verdict),
                "{a:?} {side}: {verdict}"
            );
            assert!(
                r.text.lines().any(|l| l == lookups),
                "{a:?} {side}: {lookups}"
            );
            let block = r
                .text
                .split_once("--- measurements\n")
                .map(|(_, b)| b)
                .unwrap_or_else(|| panic!("{a:?} {side}: no measurements block"));
            assert!(
                block.lines().any(|l| l.starts_with("wall_ms: "))
                    && block.lines().any(|l| l.starts_with("iterations: ")),
                "{a:?} {side}: empty measurements block"
            );
        }
        assert_eq!(masked(&quiet.text), masked(&loud.text), "{a:?}: CLI text");
        assert!(
            has_task_lines(&loud.stdout) || has_stop_line(&loud.stdout),
            "{a:?}: the loud run prints neither a task nor a stop line (vacuous)"
        );
        assert!(
            !has_task_lines(&quiet.stdout),
            "{a:?}: a task line under --quiet"
        );
        assert!(
            !has_stop_line(&quiet.stdout),
            "{a:?}: a stop line under --quiet"
        );
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// `--quiet` does not hide a user panic or the run's own failure report: the panic message
/// reaches stderr or the CLI text as it does without `--quiet`, with the same exit code.
#[test]
fn quiet_keeps_user_panic_and_failure_report() {
    let d = scratch();
    for threads in ["1", "4"] {
        let (loud, _) = export(&d, "boom", threads, &[], &[]);
        let (quiet, _) = export(&d, "boom", threads, &["--quiet"], &[]);
        assert_ne!(
            loud.code, 0,
            "--threads {threads}: the panic is not a failure"
        );
        assert_eq!(quiet.code, loud.code, "--threads {threads}: exit code");
        assert_eq!(
            masked(&quiet.text),
            masked(&loud.text),
            "--threads {threads}: CLI text"
        );
        let seen = |r: &Run| r.text.contains(BOOM) || r.stderr.contains(BOOM);
        assert!(
            seen(&loud),
            "--threads {threads}: the panic is not shown without --quiet"
        );
        assert!(
            seen(&quiet),
            "--threads {threads}: --quiet hides the user panic"
        );
        assert!(
            quiet.stderr.contains(BOOM) == loud.stderr.contains(BOOM),
            "--threads {threads}: the panic reaches stderr in one run only"
        );
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// `--quiet` is refused by every command other than export and online; the diagnostics by every
/// command other than export.
#[test]
fn quiet_and_diag_refused_on_other_commands() {
    let d = scratch();
    let cases: Vec<(Vec<&str>, &str)> = vec![
        (vec!["count", "spec", "--quiet", "--", "bits10"], "--quiet"),
        (
            vec!["count", "spec", "--threads", "4", "--quiet", "--", "bits10"],
            "--quiet",
        ),
        (vec!["conf", "--quiet", "--", "bits10"], "--quiet"),
        (vec!["replay", "--quiet", "--graph", "nosuch"], "--quiet"),
        (
            vec!["count", "spec", "--diag-set", "--", "bits10"],
            "--diag-set",
        ),
        (
            vec!["count", "spec", "--observe", "v", "--", "bits10"],
            "--observe",
        ),
        (vec!["conf", "--diag-cone", "--", "bits10"], "--diag-cone"),
        (vec!["conf", "--diag-graph", "--", "bits10"], "--diag-graph"),
        (
            vec!["online", "--spec", "nosuch", "--diag-set", "--", "bits10"],
            "--diag-set",
        ),
        (
            vec![
                "online",
                "--spec",
                "nosuch",
                "--observe",
                "v",
                "--",
                "bits10",
            ],
            "--observe",
        ),
        (
            vec!["replay", "--diag-set", "--graph", "nosuch"],
            "--diag-set",
        ),
    ];
    for (a, flag) in cases {
        let r = run(&d, &a, &[]);
        assert_eq!(r.code, 2, "{a:?}: not refused");
        assert!(
            r.text.contains(flag),
            "{a:?}: the refusal does not name {flag}"
        );
        assert!(!r.text.contains("execs="), "{a:?}: ran");
    }
    let _ = std::fs::remove_dir_all(&d);
}

// ---------------------------------------------------------------------------------------------
// Diagnostics
// ---------------------------------------------------------------------------------------------

const ALL_DIAG: [&str; 5] = [
    "--observe",
    "h",
    "--diag-cone",
    "--diag-graph",
    "--diag-set",
];

/// Off by default: no `diag:` line; with all four on, the summary bytes and the CLI text are
/// those of the run without them, at one and four threads.
#[test]
fn diag_off_by_default_and_summary_unchanged_when_on() {
    let d = scratch();
    for threads in ["1", "4"] {
        let (off, off_bytes) = export(&d, "hid", threads, &[], &[]);
        let (on, on_bytes) = export(&d, "hid", threads, &ALL_DIAG, &[]);
        assert_eq!(off.code, 0);
        assert_eq!(on.code, 0);
        assert!(
            diag_lines(&off.stderr).is_empty(),
            "--threads {threads}: diag line by default"
        );
        assert!(
            !diag_lines(&on.stderr).is_empty(),
            "--threads {threads}: no diag line when on"
        );
        assert!(off_bytes.len() > 100);
        assert!(
            on_bytes == off_bytes,
            "--threads {threads}: summary bytes differ"
        );
        assert_eq!(
            masked(&on.text),
            masked(&off.text),
            "--threads {threads}: CLI text"
        );
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// The diagnostics' values on `hid` against the hand-derived counts (sequential).
#[test]
fn diag_values_hand_derived() {
    let d = scratch();
    let (r, _) = export(&d, "hid", "1", &ALL_DIAG, &[]);
    assert_eq!(r.code, 0);
    let lines = diag_lines(&r.stderr);
    let has = |s: &str| lines.iter().any(|l| l == s);
    assert!(has("diag: graphs 512"), "{lines:?}");
    assert!(
        has("diag: observe h: distinct lines 512 (graphs without a line 0)"),
        "{lines:?}"
    );
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with("diag: set: distinct canonical graphs 512; digest ")),
        "{lines:?}"
    );
    let cone = lines
        .iter()
        .find(|l| l.starts_with("diag: cone: "))
        .unwrap_or_else(|| panic!("no cone line: {lines:?}"));
    assert!(
        cone.contains("visible events 128;"),
        "cone: v's 128 behaviours, h outside: {cone}"
    );
    let mean: f64 = cone
        .split("outside ")
        .nth(1)
        .and_then(|s| s.split(' ').next())
        .unwrap()
        .parse()
        .unwrap();
    assert!(mean > 0.0 && mean < 1.0, "{cone}");
    assert!(
        has("diag: nondet events per graph (value:graphs) 9:512"),
        "{lines:?}"
    );
    assert!(
        has("diag: receives of h per graph (value:graphs) 1:512"),
        "{lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.starts_with("diag: receives of v ")),
        "v is visible: {lines:?}"
    );
    // Observing nothing new: the distinct lines are the export's own (visible `v`: 128).
    let (r, _) = export(&d, "hid", "1", &["--observe", "v"], &[]);
    let lines = diag_lines(&r.stderr);
    assert!(
        lines
            .iter()
            .any(|l| l == "diag: observe v: distinct lines 128 (graphs without a line 0)"),
        "{lines:?}"
    );
    let _ = std::fs::remove_dir_all(&d);
}

/// The same `diag:` lines (set digest, observe, cone, histograms) sequential, at four threads,
/// and at four threads with `TRACEFORGE_HANDOUT=old`, on a program with forward revisits only
/// and on one with backward revisits.
#[test]
fn diag_same_sequential_parallel_and_old_handout() {
    let d = scratch();
    for (variant, observe) in [("hid", "h"), ("recv", "v")] {
        let flags = [
            "--observe",
            observe,
            "--diag-cone",
            "--diag-graph",
            "--diag-set",
        ];
        let (seq, _) = export(&d, variant, "1", &flags, &[]);
        let want = diag_lines(&seq.stderr);
        assert!(want.len() >= 5, "{variant}: {want:?}");
        for env in [&[][..], &[("TRACEFORGE_HANDOUT", "old")][..]] {
            for threads in ["2", "4"] {
                let (par, _) = export(&d, variant, threads, &flags, env);
                assert_eq!(par.code, 0);
                assert_eq!(
                    diag_lines(&par.stderr),
                    want,
                    "{variant} --threads {threads} {env:?}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&d);
}

// ---------------------------------------------------------------------------------------------
// Review fixes folded into ca94ea3: (a) the parallel driver's panic report under --quiet,
// (b) graphs without a canonical form under --diag-set/--diag-cone, (c) `--observe ,` refused.
// Each fails at cd9f005.
// ---------------------------------------------------------------------------------------------

/// The parallel driver's report of a panicked task or scope (`!!! PANIC in rayon …`, `Panic
/// message: …`), task ids replaced by `rtN`.
fn rayon_panic_report(stderr: &str) -> BTreeSet<String> {
    stderr
        .lines()
        .filter(|l| {
            l.starts_with("!!! PANIC in rayon")
                || l.starts_with("Panic message:")
                || l.starts_with("original panic:")
        })
        .map(|l| {
            let mut out = String::new();
            let mut rest = l;
            while let Some(i) = rest.find(" rt") {
                out.push_str(&rest[..i]);
                out.push_str(" rtN");
                rest = rest[i + 3..].trim_start_matches(|c: char| c.is_ascii_digit());
            }
            out.push_str(rest);
            out
        })
        .collect()
}

/// (a) `--quiet` keeps the parallel driver's panic report on stderr: the same report lines as
/// without it, naming the user's panic. At cd9f005 they went to /dev/null.
#[test]
fn quiet_keeps_parallel_panic_report() {
    let d = scratch();
    let (loud, _) = export(&d, "boom", "4", &[], &[]);
    let (quiet, _) = export(&d, "boom", "4", &["--quiet"], &[]);
    let want = rayon_panic_report(&loud.stderr);
    assert!(
        want.iter().any(|l| l.starts_with("!!! PANIC in rayon")),
        "no panic report without --quiet (vacuous): {want:?}"
    );
    assert!(
        want.iter()
            .any(|l| l.starts_with("original panic:") && l.contains(BOOM)),
        "the report does not name the user panic: {want:?}"
    );
    assert_eq!(
        rayon_panic_report(&quiet.stderr),
        want,
        "--quiet changes the panic report"
    );
    assert_eq!(quiet.code, loud.code);
    let _ = std::fs::remove_dir_all(&d);
}

/// (b) `ghost`: `v` sends itself 2 tossed bits, then receives one message, its own first or
/// `h`'s; `h` sends a message to `construct_thread_id(99)` (no such thread) when its toss is set,
/// then sends to `v`: 4 x 2 x 2 = 16 graphs. Set: the 8 with the send to thread 99 have no form,
/// the other 8 are distinct. Cone (porf-past of `v`): no form only when `v` receives `h`'s message
/// after the send to 99 (4); distinct forms 8 (4 with `v`'s own message, h outside; 4 with `h`'s
/// message, no send to 99). The run does
/// not panic and its summary is that of the run without the diagnostics. At cd9f005 it panicked.
#[test]
fn diag_counts_graphs_without_a_form() {
    let d = scratch();
    let (off, off_bytes) = export(&d, "ghost", "1", &[], &[]);
    assert_eq!(off.code, 0, "the export of ghost itself");
    let (on, on_bytes) = export(&d, "ghost", "1", &["--diag-set", "--diag-cone"], &[]);
    assert_eq!(on.code, 0, "--diag-set/--diag-cone on ghost");
    assert!(on_bytes == off_bytes, "summary bytes differ");
    let lines = diag_lines(&on.stderr);
    assert!(lines.iter().any(|l| l == "diag: graphs 16"), "{lines:?}");
    let set = lines
        .iter()
        .find(|l| l.starts_with("diag: set: "))
        .expect("set line");
    assert!(
        set.starts_with("diag: set: distinct canonical graphs 8; digest ")
            && set.ends_with(" (graphs without a form 8)"),
        "{set}"
    );
    let cone = lines
        .iter()
        .find(|l| l.starts_with("diag: cone: "))
        .expect("cone line");
    assert!(
        cone.contains("visible events 8;") && cone.ends_with(" (graphs without a form 4)"),
        "{cone}"
    );
    let _ = std::fs::remove_dir_all(&d);
}

/// (c) `--observe` with no name (`,`, empty) is refused before the run; at cd9f005 it ran.
#[test]
fn observe_without_a_name_refused() {
    let d = scratch();
    for list in [",", "", ",,"] {
        let (r, bytes) = export(&d, "hid", "1", &["--observe", list], &[]);
        assert_eq!(r.code, 2, "--observe {list:?}: not refused");
        assert!(
            r.text.contains("--observe needs at least one thread name"),
            "--observe {list:?}: {}",
            r.text
        );
        assert!(
            bytes.is_empty(),
            "--observe {list:?}: a summary was written"
        );
        assert!(diag_lines(&r.stderr).is_empty());
    }
    let _ = std::fs::remove_dir_all(&d);
}

// ---------------------------------------------------------------------------------------------
// TRACEFORGE_TASK_LOG
// ---------------------------------------------------------------------------------------------

/// One task-log line: (micros, kind, fields).
fn parse_log(text: &str) -> Vec<(u128, String, Vec<String>)> {
    text.lines()
        .map(|l| {
            let mut w = l.split(' ');
            let us: u128 = w
                .next()
                .unwrap()
                .parse()
                .unwrap_or_else(|_| panic!("micros: {l}"));
            let kind = w.next().unwrap_or_else(|| panic!("kind: {l}")).to_owned();
            (us, kind, w.map(str::to_owned).collect())
        })
        .collect()
}

fn num(s: &str) -> u64 {
    s.parse().unwrap_or_else(|_| panic!("not a number: {s}"))
}

/// Off by default and no effect when on: the summary bytes and CLI text are those of the run
/// without it, and without it no file appears in the run's working directory (the scratch directory).
#[test]
fn task_log_off_by_default_and_no_effect() {
    let d = scratch();
    for variant in ["bits10", "recv"] {
        let (off, off_bytes) = export(&d, variant, "4", &[], &[]);
        let listing: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert!(
            listing.is_empty(),
            "files left by a run without the task log: {listing:?}"
        );
        let log = d.join("task.log");
        let (on, on_bytes) = export(
            &d,
            variant,
            "4",
            &[],
            &[("TRACEFORGE_TASK_LOG", log.to_str().unwrap())],
        );
        assert_eq!(off.code, 0);
        assert_eq!(on.code, 0);
        assert!(log.exists(), "{variant}: no task log when set");
        assert!(off_bytes.len() > 100);
        assert!(on_bytes == off_bytes, "{variant}: summary bytes differ");
        assert_eq!(masked(&on.text), masked(&off.text), "{variant}: CLI text");
        let _ = std::fs::remove_file(&log);
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// The log's lines against the format of `mod task_log` and against each other: every spawned
/// task (`S`) begins (`B`) and ends (`E`) once; the items and revisits handed out at the splits
/// (`X`) are the ones spawned; the executions of the tasks' `E` lines plus the root's (its
/// `root:` line) are the run's 1536 executions.
#[test]
fn task_log_lines_are_consistent() {
    let d = scratch();
    let log = d.join("task.log");
    let (r, _) = export(
        &d,
        "recv",
        "4",
        &[],
        &[("TRACEFORGE_TASK_LOG", log.to_str().unwrap())],
    );
    assert_eq!(r.code, 0);
    let lines = parse_log(&std::fs::read_to_string(&log).unwrap());
    let mut spawned = BTreeMap::new();
    let (mut begun, mut ended) = (BTreeSet::new(), BTreeMap::new());
    let (mut x_items, mut x_f, mut x_b, mut x_root) = (0u64, 0u64, 0u64, 0);
    let mut x_execs: BTreeMap<String, u64> = BTreeMap::new();
    let (mut s_f, mut s_b) = (0u64, 0u64);
    for (_, kind, f) in &lines {
        match (kind.as_str(), f.len()) {
            ("S", 4) => {
                assert!(
                    spawned.insert(f[0].clone(), num(&f[1])).is_none(),
                    "S twice: {f:?}"
                );
                s_f += num(&f[2]);
                s_b += num(&f[3]);
            }
            ("B", 1) => assert!(begun.insert(f[0].clone()), "B twice: {f:?}"),
            ("E", 2) => assert!(
                ended.insert(f[0].clone(), num(&f[1])).is_none(),
                "E twice: {f:?}"
            ),
            ("X", 7) => {
                x_root += usize::from(f[0] == "root");
                *x_execs.entry(f[0].clone()).or_default() += num(&f[1]);
                x_items += num(&f[4]);
                x_f += num(&f[5]);
                x_b += num(&f[6]);
            }
            other => panic!("malformed line {kind} {f:?} ({other:?})"),
        }
    }
    assert!(x_root > 0, "the root never split");
    assert!(!spawned.is_empty(), "no task spawned");
    let ids: BTreeSet<_> = spawned.keys().cloned().collect();
    assert_eq!(begun, ids, "B vs S");
    assert_eq!(
        ended.keys().cloned().collect::<BTreeSet<_>>(),
        ids,
        "E vs S"
    );
    assert!(
        spawned.values().all(|&n| n == 1),
        "batch size 1: {spawned:?}"
    );
    assert_eq!(
        x_items,
        spawned.len() as u64,
        "items handed out vs tasks spawned"
    );
    assert_eq!((x_f, x_b), (s_f, s_b), "revisits handed out vs spawned");
    for (task, x) in &x_execs {
        if task != "root" {
            assert!(
                *x <= ended[task],
                "task {task}: split execs {x} > its total {}",
                ended[task]
            );
        }
    }
    let root: u64 = r
        .stdout
        .lines()
        .find_map(|l| l.strip_prefix("  root: "))
        .and_then(|l| l.split(' ').next())
        .map(num)
        .unwrap_or_else(|| panic!("no root line"));
    assert_eq!(
        root + ended.values().sum::<u64>(),
        1536,
        "executions in the log"
    );
    let _ = std::fs::remove_dir_all(&d);
}

// ---------------------------------------------------------------------------------------------
// TRACEFORGE_HANDOUT
// ---------------------------------------------------------------------------------------------

/// The summary bytes and CLI text at four threads are the sequential run's for every value of
/// the switch: unset, `old`, and values that are not `old`.
#[test]
fn handout_switch_keeps_summary_bytes() {
    let d = scratch();
    for variant in ["bits10", "recv"] {
        let (seq, seq_bytes) = export(&d, variant, "1", &[], &[]);
        assert_eq!(seq.code, 0);
        assert!(seq_bytes.len() > 100);
        for value in [None, Some("old"), Some("OLD"), Some("new"), Some("")] {
            let env: Vec<(&str, &str)> = value
                .map(|v| ("TRACEFORGE_HANDOUT", v))
                .into_iter()
                .collect();
            for threads in ["2", "4", "8"] {
                let (r, bytes) = export(&d, variant, threads, &[], &env);
                assert_eq!(r.code, 0);
                assert!(
                    bytes == seq_bytes,
                    "{variant} --threads {threads} {value:?}: bytes"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// Spawned tasks (`S` lines of the task log, `rtN:` lines) on a forward-only program at four
/// threads: the landed policy hands out the current queue, so tasks are spawned when the switch
/// is unset or not exactly `old`; with `old` only saved states are handed out, and a forward-only
/// program saves none, so no task is spawned.
#[test]
fn handout_old_hands_out_only_saved_states() {
    let d = scratch();
    for value in [None, Some("old"), Some("OLD"), Some("new")] {
        let log = d.join(format!("task-{}.log", NEXT.fetch_add(1, Relaxed)));
        let mut env = vec![("TRACEFORGE_TASK_LOG", log.to_str().unwrap())];
        if let Some(v) = value {
            env.push(("TRACEFORGE_HANDOUT", v));
        }
        let (r, _) = export(&d, "bits10", "4", &[], &env);
        assert_eq!(r.code, 0);
        let lines = parse_log(&std::fs::read_to_string(&log).unwrap());
        let spawns = lines.iter().filter(|(_, k, _)| k == "S").count();
        let rt = r.stdout.lines().filter(|l| l.starts_with("  rt")).count();
        let splits = lines
            .iter()
            .filter(|(_, k, f)| k == "X" && f[0] == "root")
            .count();
        assert!(splits > 0, "{value:?}: the root never split");
        if value == Some("old") {
            assert_eq!((spawns, rt), (0, 0), "old: a task was spawned");
        } else {
            assert!(
                spawns > 0 && rt > 0,
                "{value:?}: no task spawned ({spawns}, {rt})"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&d);
}
