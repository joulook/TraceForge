//! Under `export --stream` the line is encoded with the
//! execution's payload check inside; on any error the old sequence runs (the separate
//! `check_payloads`, then the unchecked encoding). Claim: exports, refusals (which error, which
//! value is named) and their precedence are those of e935d75. Expectations are derived from the
//! source (`export_inner`'s sink and the refusal order after the run):
//! - `--stream`: the first line-encoding error or collision met (`stream_refusal`), then the
//!   deferred lines (those reading a thread name) rendered with the run's names, then the first
//!   payload refusal;
//! - in memory (`--in-memory`; `--stream` is the sequential default): every line rendered (an
//!   encoding error first), then the first payload refusal, then a collision.
//!
//! Every run's outcome (exit code, the text before the measurements, the file's bytes) is also
//! appended to `$ONEPASS_DUMP` when set, so that two builds can be compared byte for byte.
//!
//! Programs (ARGS[0]; spec and implementation alike; `p` is declared payload-nameable):
//! - `undecl`: `v` sends itself the id of the invisible named thread `h`: a payload refusal naming
//!   `h`. `decl`: the same with `p`: accepted, one line.
//! - `daemon`: `v` sends the id of a daemon thread named `p` (declared): the roles check refuses
//!   the declaration before any payload check. `daemon-undecl`: the daemon is named `d`
//!   (undeclared): the payload check refuses it as a daemon (`thread tN is a daemon`).
//! - `float-tid` / `tid-float`: `v` sends `1.5f64` and the id of `h`, in either order: the float's
//!   encoding refusal wins over the payload refusal, in both modes.
//! - `two-visible`: visible `v`, `a` (in that order, not sorted); `a` sends the id of `h1` (t1), `v`
//!   the id of `h2` (t2): the payload refusal names `h1`, the least key (the
//!   value's rendering `ThreadId { opaque_id: 1 }` before `...: 2 }`), not the first in visible
//!   order (`h2`, the earlier rule).
//! - `two-in-word`: `v` sends the ids of `h2` then `h1`: names `h1` (the least rendering, not the
//!   first in the word).
//! - `pay-coll-sep`: by a 3-way choice `v` sends the id of `h`, or `1i32`, or `1u32` (the two
//!   integers render one line of two shapes): `--stream` refuses the collision (met during the
//!   run, before the payload refusal is reported); in memory the payload refusal comes first.
//! - `pay-coll-same`: `v` sends the id of `h`, then `1i32` or `1u32`: both lines read a thread
//!   name (deferred): `--stream` renders them at the end and refuses the collision there, before
//!   the payload refusal; in memory the payload refusal comes first.
//! - `pay-late`: `v` sends the id of `h`; `x` and `y` are spawned in either order and `v` then
//!   sends the id of `x` or `0u32` (`late-a` of stream_export.rs): the thread-name conflict wins
//!   over the payload refusal in both modes.
//! - `mixed`: an ordinary program (visible `a`, `b`, nondet values): byte-identical exports.
mod wg_common;

use std::path::{Path, PathBuf};
use std::sync::Arc;

use traceforge::program::{run_cli_with_payload_names, Program};
use wg_common::*;

fn self_send<T: traceforge::msg::Message + 'static>(m: T) {
    traceforge::send_msg(me(), m);
    let _: T = traceforge::recv_msg_block();
}

fn send<T: traceforge::msg::Message + 'static>(m: T) {
    traceforge::send_msg(me(), m);
}

fn recv<T: traceforge::msg::Message + 'static>() {
    let _: T = traceforge::recv_msg_block();
}

fn body(variant: &str) {
    match variant {
        "undecl" | "decl" => {
            let h = named(if variant == "undecl" { "h" } else { "p" }, || {});
            let th = h.thread().id();
            named("v", move || self_send(th));
        }
        "daemon" | "daemon-undecl" => {
            let d = traceforge::thread::Builder::new()
                .name(if variant == "daemon" { "p" } else { "d" }.to_owned())
                .spawn_daemon(|| {})
                .unwrap();
            let td = d.thread().id();
            named("v", move || self_send(td));
        }
        "float-tid" | "tid-float" => {
            let th = named("h", || {}).thread().id();
            let float_first = variant == "float-tid";
            named("v", move || {
                if float_first {
                    send(1.5f64);
                    send(th);
                    recv::<f64>();
                    recv::<traceforge::thread::ThreadId>();
                } else {
                    send(th);
                    send(1.5f64);
                    recv::<traceforge::thread::ThreadId>();
                    recv::<f64>();
                }
            });
        }
        "two-visible" => {
            let t1 = named("h1", || {}).thread().id();
            let t2 = named("h2", || {}).thread().id();
            named("v", move || self_send(t2));
            named("a", move || self_send(t1));
        }
        "two-in-word" => {
            let t1 = named("h1", || {}).thread().id();
            let t2 = named("h2", || {}).thread().id();
            named("v", move || {
                send(t2);
                send(t1);
                recv::<traceforge::thread::ThreadId>();
                recv::<traceforge::thread::ThreadId>();
            });
        }
        "pay-coll-sep" => {
            let th = named("h", || {}).thread().id();
            named("v", move || match (0..3usize).nondet_pick() {
                0 => self_send(th),
                1 => self_send(1i32),
                _ => self_send(1u32),
            });
        }
        "pay-coll-same" => {
            let th = named("h", || {}).thread().id();
            named("v", move || {
                self_send(th);
                if traceforge::nondet() {
                    self_send(1i32);
                } else {
                    self_send(1u32);
                }
            });
        }
        "pay-late" => {
            let th = named("h", || {}).thread().id();
            let x_first = traceforge::nondet();
            let (x, y) = if x_first {
                let x = named("x", || {});
                let y = named("y", || {});
                (x, y)
            } else {
                let y = named("y", || {});
                let x = named("x", || {});
                (x, y)
            };
            let tx = x.thread().id();
            let _ = y;
            named("v", move || {
                self_send(th);
                if x_first {
                    self_send(tx);
                } else {
                    self_send(0u32);
                }
            });
        }
        "mixed" => {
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

trait NondetPick {
    fn nondet_pick(self) -> usize;
}
impl NondetPick for std::ops::Range<usize> {
    fn nondet_pick(self) -> usize {
        use traceforge::Nondet;
        self.nondet()
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("mixed") => &["a", "b"],
        Some("two-visible") => &["v", "a"],
        Some("pay-late") => &["v", "x", "y"],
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

/// One export: (exit code, the text before the measurement block, the file's bytes if any).
struct Ex {
    code: u8,
    text: String,
    file: Option<Vec<u8>>,
}

fn export(dir: &Path, variant: &str, mode: &str) -> Ex {
    let out = dir.join(format!("{variant}-{mode}.jsonl"));
    let mut args: Vec<String> = ["export", "spec", "--out", out.to_str().unwrap()]
        .iter()
        .map(|s| s.to_string())
        .collect();
    match mode {
        "stream" => args.push("--stream".into()),
        // `--stream` is the sequential default (5a85f7c): the in-memory export is `--in-memory`.
        "mem" => args.push("--in-memory".into()),
        "threads4" => args.extend(["--threads".into(), "4".into()]),
        m => panic!("mode {m}"),
    }
    args.extend(["--".into(), variant.into()]);
    let (t, code) =
        run_cli_with_payload_names(&program(), traceforge::ConsType::FIFO, &args, &|_| {
            vec!["p".to_owned()]
        });
    println!("export {variant} {mode}: exit {code}\n{t}---");
    let text = t.split("--- measurements").next().unwrap().to_owned();
    let file = std::fs::read(&out).ok();
    if let Ok(dump) = std::env::var("ONEPASS_DUMP") {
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
            "=== {variant} {mode} exit {code}\n{}--- file\n{}",
            text.replace(dir.to_str().unwrap(), "<DIR>"),
            body.unwrap_or_else(|| "(none)\n".into())
        )
        .unwrap();
    }
    Ex { code, text, file }
}

fn refusal_line(e: &Ex) -> &str {
    e.text
        .lines()
        .find(|l| l.contains("refused") || l.contains("error"))
        .unwrap_or("")
}

fn dir() -> PathBuf {
    scratch()
}

#[test]
fn undeclared_thread_in_a_payload() {
    let d = dir();
    for mode in ["stream", "mem", "threads4"] {
        let e = export(&d, "undecl", mode);
        assert_ne!(e.code, 0, "{mode}");
        assert!(
            e.text
                .contains("named `h` is not declared payload-nameable"),
            "{mode}: {}",
            e.text
        );
        assert!(e.file.is_none(), "{mode}: a file after a refusal");
    }
    // the declared thread: accepted, the same file in every mode
    let (s, m, t) = (
        export(&d, "decl", "stream"),
        export(&d, "decl", "mem"),
        export(&d, "decl", "threads4"),
    );
    assert_eq!((s.code, m.code, t.code), (0, 0, 0), "{}", s.text);
    assert!(s.file.is_some() && s.file == m.file && m.file == t.file);
}

#[test]
fn daemon_thread_in_a_payload() {
    let d = dir();
    for mode in ["stream", "mem", "threads4"] {
        let e = export(&d, "daemon", mode);
        assert_ne!(e.code, 0, "{mode}");
        assert!(
            e.text
                .contains("declared payload-nameable name is a daemon: \"p\""),
            "{mode}: {}",
            e.text
        );
        assert!(e.file.is_none());
        let e = export(&d, "daemon-undecl", mode);
        assert_ne!(e.code, 0, "{mode}");
        assert!(
            e.text.contains("thread t1 is a daemon"),
            "{mode}: {}",
            e.text
        );
        assert!(e.file.is_none());
    }
}

#[test]
fn encoding_refusal_wins_over_payload_refusal_in_either_order() {
    let d = dir();
    for v in ["float-tid", "tid-float"] {
        for mode in ["stream", "mem"] {
            let e = export(&d, v, mode);
            assert_ne!(e.code, 0, "{v} {mode}");
            assert!(e.text.contains("a float"), "{v} {mode}: {}", e.text);
            assert!(
                !e.text.contains("payload-nameable"),
                "{v} {mode}: {}",
                e.text
            );
            assert!(e.file.is_none());
        }
        let _ = export(&d, v, "threads4");
    }
}

// Of two payload faults, the one with the least key (the value's `Debug`
// rendering) is reported, in every mode: `h1` (t1) before `h2` (t2), whatever the visible order
// or the order in the word.
#[test]
fn the_named_value_is_the_least_rendering() {
    let d = dir();
    for v in ["two-visible", "two-in-word"] {
        let mut lines = Vec::new();
        for mode in ["stream", "mem", "threads4"] {
            let e = export(&d, v, mode);
            assert_ne!(e.code, 0, "{v} {mode}");
            assert!(
                e.text
                    .contains("thread t1 named `h1` is not declared payload-nameable"),
                "{v} {mode}: {}",
                refusal_line(&e)
            );
            assert!(!e.text.contains("`h2`"), "{v} {mode}: {}", e.text);
            lines.push(refusal_line(&e).to_owned());
        }
        assert!(lines.windows(2).all(|w| w[0] == w[1]), "{v}: {lines:?}");
    }
}

#[test]
fn collision_and_payload_precedence() {
    let d = dir();
    for v in ["pay-coll-sep", "pay-coll-same"] {
        let s = export(&d, v, "stream");
        assert_ne!(s.code, 0);
        assert!(
            s.text.contains("two entries render the same line"),
            "{v} stream: {}",
            s.text
        );
        assert!(
            !s.text.contains("payload-nameable"),
            "{v} stream: {}",
            s.text
        );
        let m = export(&d, v, "mem");
        assert_ne!(m.code, 0);
        assert!(
            m.text
                .contains("named `h` is not declared payload-nameable"),
            "{v} mem: {}",
            m.text
        );
        let _ = export(&d, v, "threads4");
    }
}

#[test]
fn late_name_conflict_wins_over_payload_refusal() {
    let d = dir();
    for mode in ["stream", "mem"] {
        let e = export(&d, "pay-late", mode);
        assert_ne!(e.code, 0, "{mode}");
        assert!(
            e.text.contains("in one graph and") && !e.text.contains("payload-nameable"),
            "{mode}: {}",
            e.text
        );
    }
    let _ = export(&d, "pay-late", "threads4");
}

#[test]
fn ordinary_program_byte_identical() {
    let d = dir();
    let (s, m, t) = (
        export(&d, "mixed", "stream"),
        export(&d, "mixed", "mem"),
        export(&d, "mixed", "threads4"),
    );
    assert_eq!((s.code, m.code, t.code), (0, 0, 0));
    assert!(s.file.is_some());
    assert!(s.file == m.file, "stream and in-memory differ");
    assert!(m.file == t.file, "in-memory and --threads 4 differ");
}
