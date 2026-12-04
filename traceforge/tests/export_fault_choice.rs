//! Every export mode collects the run's encoding, collision and
//! payload faults and reports one: first by kind, then by the least key (the value's `Debug`
//! rendering, then the byte offset where parsing stopped, then the visible thread's name; equal
//! keys: the smaller refusal text). Expectations are derived from the rule, not from runs:
//! - sequential `--stream` and `--threads 4 --stream`: Encoding (a line that reads no thread
//!   name) < Collision < NamedEncoding (a line that reads one) < Payload;
//! - sequential `--in-memory` and `--threads 4` (in memory): Encoding (either) < Payload < Collision.
//!
//! So the refusal is byte-identical between the sequential and the partitioned export of one
//! precedence, and across repeated runs. Not asserted across the two precedences where they
//! differ, nor where the design keeps a difference (a renumbered thread's `Thread` refusal, the
//! residual collision of one shape, the "of the run" / "of this graph" wording): no fixture here
//! has a renumbered thread, a one-shape collision or a thread missing from a graph.
//!
//! Faulty values: `Bad(n)` renders `@n` (does not parse at byte 0: `Unparsed`); an `f64` is
//! refused (`Refused`, "holds a float"); the id of the invisible thread `h` is a payload fault
//! (`p` is the only declared payload-nameable thread); the id of the unnamed thread `u` is a
//! `Thread` fault ("has no name"), in a line that reads a thread name; `1i32` and `1u32` render one
//! line from two shapes (a collision). Threads are spawned before any choice, so their numbers
//! are the same in every execution.
//!
//! Every outcome is appended to `$FAULT_DUMP` when set, so two builds can be compared byte for byte.
mod wg_common;

use std::path::Path;
use std::sync::Arc;

use traceforge::program::{run_cli_with_payload_names, Program};
use wg_common::*;

/// Renders `@n`: outside the `Debug` grammar at byte 0.
#[derive(Clone, PartialEq)]
struct Bad(u8);
impl std::fmt::Debug for Bad {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "@{}", self.0)
    }
}

/// Both render `@1` (one key but for the thread); their refusal texts differ by the type name, and
/// `Ab` < `Zb` is opposite to the thread order `v` < `w`.
#[derive(Clone, PartialEq)]
struct Zb(u8);
impl std::fmt::Debug for Zb {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "@{}", self.0)
    }
}
#[derive(Clone, PartialEq)]
struct Ab(u8);
impl std::fmt::Debug for Ab {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "@{}", self.0)
    }
}

fn self_send<T: traceforge::msg::Message + 'static>(m: T) {
    traceforge::send_msg(me(), m);
    let _: T = traceforge::recv_msg_block();
}

fn pick(n: usize) -> usize {
    use traceforge::Nondet;
    (0..n).nondet()
}

/// What `v` sends in one execution.
#[derive(Clone, Copy)]
enum Act {
    Unp(u8),
    Float(f64),
    /// The id of `h` (a payload fault).
    H,
    /// The id of `u` (a `Thread` fault).
    U,
    /// The id of `p` (declared) and `1.5f64`, in one line: an encoding fault in a line that reads
    /// a thread name.
    PFloat,
    I32,
    U32,
}

/// `h`, `p` (named) and `u` (unnamed) are spawned first; then `v` sends, by a choice among
/// `sends`, one of them.
fn choose(sends: &'static [Act]) {
    let th = named("h", || {}).thread().id();
    let tp = named("p", || {}).thread().id();
    let tu = traceforge::thread::spawn(|| {}).thread().id();
    named("v", move || {
        let s = if sends.len() == 1 {
            sends[0]
        } else {
            sends[pick(sends.len())]
        };
        match s {
            Act::Unp(n) => self_send(Bad(n)),
            Act::Float(x) => self_send(x),
            Act::H => self_send(th),
            Act::U => self_send(tu),
            Act::PFloat => {
                traceforge::send_msg(me(), tp);
                traceforge::send_msg(me(), 1.5f64);
                let _: traceforge::thread::ThreadId = traceforge::recv_msg_block();
                let _: f64 = traceforge::recv_msg_block();
            }
            Act::I32 => self_send(1i32),
            Act::U32 => self_send(1u32),
        }
    });
}

fn body(variant: &str) {
    use Act::*;
    match variant {
        // (1) one fault of each kind
        "unparsed" => choose(&[Unp(1)]),
        "float" => choose(&[Float(1.5)]),
        "payload" => choose(&[H]),
        "collision" => choose(&[I32, U32]),
        "noname" => choose(&[U]),
        // (2) two kinds, both orders of the choice
        "enc-pay" => choose(&[Unp(1), H]),
        "pay-enc" => choose(&[H, Unp(1)]),
        "coll-pay" => choose(&[I32, U32, H]),
        "pay-coll" => choose(&[H, I32, U32]),
        "named-coll" => choose(&[PFloat, I32, U32]),
        "coll-named" => choose(&[I32, U32, PFloat]),
        // (3) one kind in several executions, keys differing in the line
        "lines-21" => choose(&[Unp(2), Unp(1)]),
        "lines-12" => choose(&[Unp(1), Unp(2)]),
        "floats-21" => choose(&[Float(2.5), Float(1.5)]),
        // (3) ... in the thread name only: `v` or `w` sends `@1`, the other `0u32`
        "thread-only" => {
            let v_bad = traceforge::nondet();
            named("v", move || {
                if v_bad {
                    self_send(Bad(1))
                } else {
                    self_send(0u32)
                }
            });
            named("w", move || {
                if v_bad {
                    self_send(0u32)
                } else {
                    self_send(Bad(1))
                }
            });
        }
        // (4) two faulty values in one execution
        "two-in-word" => {
            named("v", || {
                traceforge::send_msg(me(), Bad(2));
                traceforge::send_msg(me(), Bad(1));
                let _: Bad = traceforge::recv_msg_block();
                let _: Bad = traceforge::recv_msg_block();
            });
        }
        // visible `v`, `a`: the line encodes `a` (`@2`) first; the least key is `v`'s `@1`
        "two-threads" => {
            named("v", || self_send(Bad(1)));
            named("a", || self_send(Bad(2)));
        }
        // (5) a fault in a line that reads a thread name, with a payload fault
        "noname-pay" => choose(&[U, H]),
        "pay-noname" => choose(&[H, U]),
        // (6) a collision with an encoding fault
        "enc-coll" => choose(&[Unp(1), I32, U32]),
        "coll-enc" => choose(&[I32, U32, Unp(1)]),
        // (3) the thread name only, with texts that differ: `v` sends `Zb(1)`, `w` sends `Ab(1)`
        // (both `@1`), in one execution, or each in its own execution
        "thread-types-same" => {
            named("v", || self_send(Zb(1)));
            named("w", || self_send(Ab(1)));
        }
        "thread-types-apart" => {
            let v_bad = traceforge::nondet();
            named("v", move || {
                if v_bad {
                    self_send(Zb(1))
                } else {
                    self_send(0u32)
                }
            });
            named("w", move || {
                if v_bad {
                    self_send(0u32)
                } else {
                    self_send(Ab(1))
                }
            });
        }
        // `--assertions-as-err`, `export impl`: an encoding fault and a
        // failed assertion in main, in one execution (main asserts after `v` sent `@1`) or in
        // two; and an encoding fault with an assertion outside main only (thread `x`).
        "main-assert-same" => {
            let v = named("v", || self_send(Bad(1)));
            v.join().unwrap();
            traceforge::assert(false);
        }
        "main-assert-apart" => {
            let fault = traceforge::nondet();
            let v = named("v", move || {
                if fault {
                    self_send(Bad(1))
                } else {
                    self_send(0u32)
                }
            });
            v.join().unwrap();
            if !fault {
                traceforge::assert(false);
            }
        }
        "other-assert" => {
            let x = named("x", || traceforge::assert(false));
            let v = named("v", || self_send(Bad(1)));
            let _ = x.join();
            v.join().unwrap();
        }
        // regression: no refusal
        "clean" => {
            let b = named("b", || {
                let _: u32 = traceforge::recv_msg_block();
                let _: u32 = traceforge::recv_msg_block();
            });
            let tb = b.thread().id();
            named("a", move || {
                let first: u32 = if traceforge::nondet() { 10 } else { 1 };
                traceforge::send_msg(tb, first);
                if traceforge::nondet() {
                    traceforge::send_msg(tb, 2u32);
                }
            });
        }
        other => panic!("unknown variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("thread-only") | Some("thread-types-same") | Some("thread-types-apart") => &["v", "w"],
        Some("two-threads") => &["v", "a"],
        Some("clean") => &["a", "b"],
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

const MODES: [&str; 4] = ["stream", "mem", "par", "par-stream"];

/// One export: (exit code, the refusal line or "", the file's bytes if any).
struct Ex {
    code: u8,
    refusal: String,
    file: Option<Vec<u8>>,
}

fn export(dir: &Path, variant: &str, mode: &str, run: usize) -> Ex {
    export_side(dir, variant, mode, run, "spec", &[])
}

/// [`export`] of `side` with `extra` flags (`--assertions-as-err` needs `impl`).
fn export_side(
    dir: &Path,
    variant: &str,
    mode: &str,
    run: usize,
    side: &str,
    extra: &[&str],
) -> Ex {
    let out = dir.join(format!("{variant}-{mode}-{run}.jsonl"));
    let mut args: Vec<String> = ["export", side, "--out", out.to_str().unwrap()]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let flags: &[&str] = match mode {
        "stream" => &["--stream"],
        "mem" => &["--in-memory"],
        "par" => &["--threads", "4"],
        "par-stream" => &["--threads", "4", "--stream"],
        m => panic!("mode {m}"),
    };
    args.extend(flags.iter().map(|s| s.to_string()));
    args.extend(extra.iter().map(|s| s.to_string()));
    args.extend(["--".into(), variant.into()]);
    let (t, code) =
        run_cli_with_payload_names(&program(), traceforge::ConsType::FIFO, &args, &|_| {
            vec!["p".to_owned()]
        });
    println!("export {variant} {mode} #{run}: exit {code}\n{t}---");
    let refusal = t
        .lines()
        .find(|l| l.contains("export refused: "))
        .unwrap_or("")
        .to_owned();
    let file = std::fs::read(&out).ok();
    if let Ok(dump) = std::env::var("FAULT_DUMP") {
        use std::io::Write as _;
        let mut f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(dump)
            .unwrap();
        let body = file
            .as_ref()
            .map(|b| String::from_utf8_lossy(b).into_owned());
        writeln!(
            f,
            "=== {variant} {mode} #{run} exit {code}\n{refusal}\n--- file\n{}",
            body.unwrap_or_else(|| "(none)\n".into())
        )
        .unwrap();
    }
    Ex {
        code,
        refusal,
        file,
    }
}

/// The variant in every mode, twice each; the stream refusals (sequential and partitioned) are
/// one text, the in-memory refusals another; returns (stream's, in memory's).
fn refusals(variant: &str) -> (String, String) {
    refusals_side(variant, "spec", &[])
}

fn refusals_side(variant: &str, side: &str, extra: &[&str]) -> (String, String) {
    let d = scratch();
    let mut by_mode = Vec::new();
    for mode in MODES {
        let a = export_side(&d, variant, mode, 0, side, extra);
        let b = export_side(&d, variant, mode, 1, side, extra);
        assert_eq!(a.code, 2, "{variant} {mode}: not refused");
        assert!(a.file.is_none(), "{variant} {mode}: a file after a refusal");
        assert_eq!(a.refusal, b.refusal, "{variant} {mode}: two runs");
        by_mode.push(a.refusal);
    }
    assert_eq!(
        by_mode[0], by_mode[3],
        "{variant}: --stream against --threads 4 --stream"
    );
    assert_eq!(
        by_mode[1], by_mode[2],
        "{variant}: --in-memory against --threads 4"
    );
    (by_mode[0].clone(), by_mode[1].clone())
}

fn unparsed(r: &str, n: u8) -> bool {
    r.contains("does not parse at byte 0") && r.ends_with(&format!(": @{n}"))
}

fn float(r: &str, x: &str) -> bool {
    r.contains("holds a float") && r.ends_with(&format!(": {x}"))
}

fn payload_h(r: &str) -> bool {
    r.contains("named `h` is not declared payload-nameable")
}

fn noname(r: &str) -> bool {
    r.contains("has no name")
}

fn collision(r: &str) -> bool {
    r.contains("two entries render the same line")
}

// (1) a single fault of each kind: the same refusal in every mode.

#[test]
fn single_faults() {
    for (variant, check) in [
        ("unparsed", (|r: &str| unparsed(r, 1)) as fn(&str) -> bool),
        ("float", |r| float(r, "1.5")),
        ("payload", payload_h),
        ("collision", collision),
        ("noname", noname),
    ] {
        let (s, m) = refusals(variant);
        assert!(check(&s), "{variant} stream: {s}");
        assert_eq!(
            s, m,
            "{variant}: the two precedences agree on a single fault"
        );
    }
}

// (2) two kinds in one run, both orders of the choice.

#[test]
fn encoding_beats_payload_in_every_mode() {
    for variant in ["enc-pay", "pay-enc"] {
        let (s, m) = refusals(variant);
        assert!(unparsed(&s, 1), "{variant} stream: {s}");
        assert!(unparsed(&m, 1), "{variant} in memory: {m}");
    }
}

#[test]
fn collision_and_payload_follow_the_mode() {
    for variant in ["coll-pay", "pay-coll"] {
        let (s, m) = refusals(variant);
        assert!(collision(&s), "{variant} stream (Collision < Payload): {s}");
        assert!(
            payload_h(&m),
            "{variant} in memory (Payload < Collision): {m}"
        );
    }
}

#[test]
fn a_named_line_fault_and_a_collision_follow_the_mode() {
    for variant in ["named-coll", "coll-named"] {
        let (s, m) = refusals(variant);
        assert!(
            collision(&s),
            "{variant} stream (Collision < NamedEncoding): {s}"
        );
        assert!(
            float(&m, "1.5"),
            "{variant} in memory (Encoding < Collision): {m}"
        );
    }
}

// (3) one kind in several executions: the least line, whatever the order.

#[test]
fn the_least_line_among_executions() {
    for variant in ["lines-21", "lines-12"] {
        let (s, m) = refusals(variant);
        assert!(unparsed(&s, 1), "{variant} stream: {s}");
        assert_eq!(s, m, "{variant}");
    }
    let (s, m) = refusals("floats-21");
    assert!(float(&s, "1.5"), "floats stream: {s}");
    assert_eq!(s, m);
}

/// Keys equal but for the visible thread give one text (the thread is not printed); the choice is
/// still the same in every mode and run. (Keys equal but for the column cannot be made from
/// values: the offset is a function of the rendering; see the unit tests.)
#[test]
fn keys_differing_in_the_thread_only() {
    let (s, m) = refusals("thread-only");
    assert!(unparsed(&s, 1), "{s}");
    assert_eq!(s, m);
}

// (4) two faulty values in one execution: the least key, not the encoding order.

#[test]
fn the_least_value_within_one_execution() {
    for variant in ["two-in-word", "two-threads"] {
        let (s, m) = refusals(variant);
        assert!(unparsed(&s, 1), "{variant} stream: {s}");
        assert!(unparsed(&m, 1), "{variant} in memory: {m}");
    }
}

// (5) a fault in a line that reads a thread name, with a payload fault.

#[test]
fn a_named_line_fault_beats_a_payload_fault() {
    for variant in ["noname-pay", "pay-noname"] {
        let (s, m) = refusals(variant);
        assert!(
            noname(&s),
            "{variant} stream (NamedEncoding < Payload): {s}"
        );
        assert!(noname(&m), "{variant} in memory (Encoding < Payload): {m}");
    }
}

// (6) a collision with an encoding fault: the encoding fault in both precedences.

#[test]
fn encoding_beats_collision_in_every_mode() {
    for variant in ["enc-coll", "coll-enc"] {
        let (s, m) = refusals(variant);
        assert!(unparsed(&s, 1), "{variant} stream: {s}");
        assert!(unparsed(&m, 1), "{variant} in memory: {m}");
    }
}

// Regression: a run with no fault writes one file in every mode and run.

#[test]
fn refusal_free_runs_write_one_file_in_every_mode() {
    let d = scratch();
    let mut files = Vec::new();
    for mode in MODES {
        for run in 0..2 {
            let e = export(&d, "clean", mode, run);
            assert_eq!(e.code, 0, "clean {mode}: {}", e.refusal);
            files.push(e.file.expect("a file"));
        }
    }
    assert!(files.windows(2).all(|w| w[0] == w[1]), "the files differ");
    let text = String::from_utf8(files[0].clone()).unwrap();
    assert_eq!(text.lines().count(), 1 + 4, "the header and four lines");
}

/// Through the CLI: two keys equal but for the visible thread (`v` < `w`),
/// with refusal texts whose order is the opposite (`Ab` < `Zb`): `v`'s `Zb` is reported, in one
/// execution and across two, in every mode.
#[test]
fn keys_differing_in_the_thread_only_with_different_texts() {
    for variant in ["thread-types-same", "thread-types-apart"] {
        let (s, m) = refusals(variant);
        for r in [&s, &m] {
            assert!(r.contains("does not parse at byte 0"), "{variant}: {r}");
            assert!(r.contains("Zb`"), "{variant}: not v's value: {r}");
            assert!(!r.contains("Ab`"), "{variant}: w's value: {r}");
        }
        assert_eq!(s, m, "{variant}");
    }
}

/// Under `--assertions-as-err` a failed assertion in main refuses the run
/// (B9; `ExportError::SpecErrors(n)`, "the program raised {n} assertion failure(s)", n the run's
/// visible errors and invisible-thread diagnostics: here main's one), before any fault is
/// reported; so in every mode, the same text, whether the fault shares the execution or not.
#[test]
fn an_assertion_in_main_beats_an_encoding_fault() {
    for variant in ["main-assert-same", "main-assert-apart"] {
        let (s, m) = refusals_side(variant, "impl", &["--assertions-as-err"]);
        let want = "program: export refused: the program raised 1 assertion failure(s)";
        assert_eq!(s, want, "{variant} stream");
        assert_eq!(m, want, "{variant} in memory");
    }
}

/// An assertion outside main only is counted, not refused (B9): the encoding fault is reported.
#[test]
fn an_assertion_outside_main_leaves_the_encoding_fault() {
    let (s, m) = refusals_side("other-assert", "impl", &["--assertions-as-err"]);
    assert!(unparsed(&s, 1), "stream: {s}");
    assert_eq!(s, m);
}
