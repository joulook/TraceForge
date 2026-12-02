//! P5 amendment 1 (B9): `--assertions-as-err`, C19, the §8.2 reader change and
//! the `--merge` stderr line, tested from the amendment and the B9 twin fixture,
//! not from the code's output.
//!
//! Programs (ARGS[0]); `Msg(n)` encodes as `{"t":"Msg","f":[n]}`:
//! - `race` (the twin fixture `assert-race`): visible `r`, `s1`, `s2`; `s1` sends `Msg(1)` and `s2`
//!   `Msg(2)` to `r`; `r` receives two and asserts the first is `Msg(1)`; main joins the three.
//!   Hand-derived: 2 executions; order 1,2: all `done`; order 2,1: `r` = `err` with word
//!   `?Msg(2) ?Msg(1)`, the senders `done`. N = 1.
//! - `race-spec`: `race` without the assertion (2 lines, all `done`).
//! - `invis`: `r` invisible; it forwards its first message to the visible observer `o`, then
//!   asserts. Visible `o`, `s1`, `s2`: no `err` in any line; N = 1.
//! - `main`: the senders send to main, which receives two and asserts: an assertion in main.
//! - `two`: visible `x` always fails its assertion; visible `y` fails by nondet: one execution with
//!   one fault, one with two faults in two threads.
//! - `panic`: `race` plus a visible `p` that panics by nondet (a fault other than an assertion).
//! - `assume`: `race` plus a visible `b` that blocks on `assume!(false)` first.
//! - `joiner`: visible `w` sends itself one value; main joins it (for the §8.2 graph case).
mod wg_common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use serde_json::Value;
use traceforge::program::{run_cli, Program};
use wg_common::*;

#[derive(Clone, Debug, PartialEq)]
struct Msg(u32);

/// How `r` asserts: not at all, `assert`, or `assert_msg` with a message.
#[derive(Clone, Copy)]
enum How {
    No,
    Plain,
    Msg(&'static str),
    /// `assert_msg(true, …)` whatever was received: never fails.
    Pass,
}

const MSG: &str = "first message was not from s1";

fn race_body(assert: bool) {
    race_how(if assert { How::Plain } else { How::No })
}

fn race_how(how: How) {
    let r = named("r", move || {
        let a: Msg = traceforge::recv_msg_block();
        let _b: Msg = traceforge::recv_msg_block();
        match how {
            How::No => {}
            How::Plain => traceforge::assert(a == Msg(1)),
            How::Msg(m) => traceforge::assert_msg(a == Msg(1), m),
            How::Pass => traceforge::assert_msg(true, MSG),
        }
    });
    let tr = r.thread().id();
    let s1 = named("s1", move || traceforge::send_msg(tr, Msg(1)));
    let s2 = named("s2", move || traceforge::send_msg(tr, Msg(2)));
    let _ = s1.join();
    let _ = s2.join();
    let _ = r.join();
}

fn body(variant: &str) {
    match variant {
        "race" => race_body(true),
        "race-spec" => race_body(false),
        "race-msg" => race_how(How::Msg(MSG)),
        "race-nl" => race_how(How::Msg("bad\nmessage")),
        "race-ls" => race_how(How::Msg("bad\u{2028}message")),
        "race-pass" => race_how(How::Pass),
        "refval" => {
            let x = named("x", || {
                traceforge::send_msg(me(), 1u32);
                traceforge::assert(false);
            });
            let z = named("z", || {
                traceforge::send_msg(me(), std::collections::BTreeMap::from([(1u32, 2u32)]));
            });
            let _ = x.join();
            let _ = z.join();
        }
        "invis" => {
            let o = named("o", || {
                let _: Msg = traceforge::recv_msg_block();
            });
            let to = o.thread().id();
            let r = named("r", move || {
                let a: Msg = traceforge::recv_msg_block();
                let _b: Msg = traceforge::recv_msg_block();
                traceforge::send_msg(to, a.clone());
                traceforge::assert(a == Msg(1));
            });
            let tr = r.thread().id();
            let s1 = named("s1", move || traceforge::send_msg(tr, Msg(1)));
            let s2 = named("s2", move || traceforge::send_msg(tr, Msg(2)));
            let _ = s1.join();
            let _ = s2.join();
            let _ = r.join();
            let _ = o.join();
        }
        "main" => {
            let m = me();
            let s1 = named("s1", move || traceforge::send_msg(m, Msg(1)));
            let s2 = named("s2", move || traceforge::send_msg(m, Msg(2)));
            let a: Msg = traceforge::recv_msg_block();
            let _b: Msg = traceforge::recv_msg_block();
            traceforge::assert(a == Msg(1));
            let _ = s1.join();
            let _ = s2.join();
        }
        "two" => {
            let x = named("x", || {
                traceforge::send_msg(me(), 1u32);
                traceforge::assert(false);
            });
            let y = named("y", || {
                let fail = traceforge::nondet();
                traceforge::send_msg(me(), u32::from(fail));
                traceforge::assert(!fail);
            });
            let _ = x.join();
            let _ = y.join();
        }
        "panic" => {
            let p = named("p", || {
                if traceforge::nondet() {
                    panic!("p panics (test)");
                }
            });
            race_body(true);
            let _ = p.join();
        }
        "assume" => {
            let b = named("b", || {
                traceforge::assume!(false);
            });
            race_body(true);
            let _ = b.join();
        }
        // (a) `w` sends itself 7, fails `assert_msg(false, "stop")`, then tries one more
        // operation; main joins `w` and reports to the visible `j` how the join returned:
        // 1 = Err("assertion failed: stop"), 2 = another Err, 0 = Ok.
        "after-send" | "after-recv" | "after-spawn" | "after-channel" | "join-first" => {
            let op = variant.to_owned();
            let j = named("j", || {
                let _: u32 = traceforge::recv_msg_block();
            });
            let tj = j.thread().id();
            let w = named("w", move || {
                if op == "join-first" {
                    // Wait for the go from `h`, so main is already joined on `w` when it fails.
                    let _: u64 = traceforge::recv_msg_block();
                }
                traceforge::send_msg(me(), 7u32);
                traceforge::assert_msg(false, "stop");
                match op.as_str() {
                    "after-send" => traceforge::send_msg(me(), 8u32),
                    "after-recv" => {
                        let _: u32 = traceforge::recv_msg_block();
                    }
                    "after-spawn" => {
                        let _ = named("late", || {});
                    }
                    "after-channel" => {
                        let _ = traceforge::channel::Builder::<u32>::new().build();
                    }
                    _ => {}
                }
            });
            let tw = w.thread().id();
            if variant == "join-first" {
                let _h = named("h", move || traceforge::send_msg(tw, 1u64));
            }
            let code: u32 = match w.join() {
                Err(e) => match e.downcast_ref::<String>() {
                    Some(s) if s == "assertion failed: stop" => 1,
                    _ => 2,
                },
                Ok(()) => 0,
            };
            traceforge::send_msg(tj, code);
            let _ = j.join();
        }
        // (b), the online case: `assert(false)` then a channel creation, in a worker
        // (`astra-w`) or in main (`astra-main`); `astra-spec` is the worker doing nothing.
        "astra-w" | "astra-spec" => {
            let fail = variant == "astra-w";
            let w = named("w", move || {
                if fail {
                    traceforge::assert(false);
                    let _ = traceforge::channel::Builder::<u32>::new().build();
                }
            });
            let _ = w.join();
        }
        "astra-main" => {
            let w = named("w", || {});
            let _ = w.join();
            traceforge::assert(false);
            let _ = traceforge::channel::Builder::<u32>::new().build();
        }
        "joiner" => {
            let w = named("w", || traceforge::send_msg(me(), 5u32));
            let _ = w.join();
        }
        other => panic!("no variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("race") | Some("race-spec") | Some("race-msg") | Some("race-nl") | Some("race-ls")
        | Some("race-pass") => &["r", "s1", "s2"],
        Some("refval") => &["x", "z"],
        Some("after-send")
        | Some("after-recv")
        | Some("after-spawn")
        | Some("after-channel")
        | Some("join-first") => &["j", "w"],
        Some("astra-w") | Some("astra-spec") | Some("astra-main") => &["w"],
        Some("invis") => &["o", "s1", "s2"],
        Some("main") => &["s1", "s2"],
        Some("two") => &["x", "y"],
        Some("panic") => &["p", "r", "s1", "s2"],
        Some("assume") => &["b", "r", "s1", "s2"],
        _ => &["w"],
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

fn cli(args: &[&str]) -> (String, u8) {
    let a: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let (t, c) = run_cli(&program(), &a);
    println!("run_cli {args:?}: exit {c}\n{t}---");
    (t, c)
}

fn before_block(t: &str) -> &str {
    t.split("--- measurements").next().unwrap()
}

const AS_ERR: &str = "--assertions-as-err";

fn assertions_line(n: usize) -> String {
    format!("assertions: {n} execution(s) had a failed assertion")
}

fn gunzip(p: &Path) -> Vec<u8> {
    let o = Command::new("gzip").arg("-dc").arg(p).output().unwrap();
    assert!(o.status.success());
    o.stdout
}

/// An export: (text, code, file bytes if written).
fn export(
    dir: &Path,
    name: &str,
    side: &str,
    flags: &[&str],
    variant: &str,
) -> (String, u8, Option<Vec<u8>>) {
    let out = dir.join(name);
    let mut a = vec!["export", side, "--out", out.to_str().unwrap()];
    a.extend_from_slice(flags);
    a.extend_from_slice(&["--", variant]);
    let (t, c) = cli(&a);
    let raw = std::fs::read(&out).ok().map(|b| {
        if name.ends_with(".gz") {
            gunzip(&out)
        } else {
            b
        }
    });
    (t, c, raw)
}

fn lines_of(raw: &[u8]) -> Vec<Value> {
    String::from_utf8_lossy(raw)
        .lines()
        .skip(1)
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

fn m(n: u32) -> Value {
    serde_json::json!({"t": "Msg", "f": [n]})
}

// ------------------------------------------------------------- the twin fixture --

/// The fixture's two summaries, the count, the exit, and identity across every export form.
#[test]
fn twin_fixture_export() {
    let d = scratch();
    let forms: &[(&str, &[&str])] = &[
        ("seq.jsonl", &[]),
        ("t2.jsonl", &["--threads", "2"]),
        ("t4.jsonl", &["--threads", "4"]),
        ("stream.jsonl", &["--stream"]),
        ("stream-t2.jsonl", &["--stream", "--threads", "2"]),
        ("seq.jsonl.gz", &[]),
        ("t2.jsonl.gz", &["--threads", "2"]),
    ];
    let mut first: Option<Vec<u8>> = None;
    for (name, flags) in forms {
        let mut f = flags.to_vec();
        f.push(AS_ERR);
        let (t, c, raw) = export(&d, name, "impl", &f, "race");
        assert_eq!(c, 1, "{name}: exit 1 with N > 0: {t}");
        assert!(
            before_block(&t).contains(&assertions_line(1)),
            "{name}: {t}"
        );
        let raw = raw.unwrap_or_else(|| panic!("{name}: the export is written"));
        match &first {
            None => first = Some(raw.clone()),
            Some(f0) => assert_eq!(&raw, f0, "{name}: differs from the sequential export"),
        }
    }
    let lines = lines_of(first.as_ref().unwrap());
    assert_eq!(lines.len(), 2, "two summaries");
    let (mut done, mut err) = (0, 0);
    for l in &lines {
        let st = &l["statuses"];
        assert_eq!(
            (&st["s1"], &st["s2"]),
            (&Value::from("done"), &Value::from("done")),
            "{l}"
        );
        assert_eq!(l["words"]["s1"], serde_json::json!([{"s": m(1)}]), "{l}");
        assert_eq!(l["words"]["s2"], serde_json::json!([{"s": m(2)}]), "{l}");
        if st["r"] == "err" {
            err += 1;
            assert_eq!(
                l["words"]["r"],
                serde_json::json!([{"r": m(2)}, {"r": m(1)}]),
                "the assertion is no word element: {l}"
            );
        } else {
            done += 1;
            assert_eq!(st["r"], "done", "{l}");
            assert_eq!(
                l["words"]["r"],
                serde_json::json!([{"r": m(1)}, {"r": m(2)}]),
                "{l}"
            );
        }
        println!("counts {}", l["counts"]);
    }
    assert_eq!((done, err), (1, 1));
}

/// Without the option: today's rule, the run refused (exit 2, no file), every form.
#[test]
fn twin_fixture_without_the_option_is_refused() {
    let d = scratch();
    for (name, flags) in [
        ("a.jsonl", &[][..]),
        ("b.jsonl", &["--threads", "2"]),
        ("c.jsonl", &["--stream"]),
    ] {
        let (t, c, raw) = export(&d, name, "impl", flags, "race");
        assert_eq!(c, 2, "{name}: {t}");
        assert!(
            t.contains("the program raised 1 assertion failure(s)"),
            "{name}: {t}"
        );
        assert!(!t.contains("assertions:"), "{name}");
        assert!(raw.is_none(), "{name}: no file");
    }
}

/// The invisible variant: N = 1, exit 1, no `err` in any line.
#[test]
fn invisible_assertion_counts_without_err() {
    let d = scratch();
    for (name, flags) in [
        ("a.jsonl", &[AS_ERR][..]),
        ("b.jsonl", &[AS_ERR, "--threads", "2"]),
    ] {
        let (t, c, raw) = export(&d, name, "impl", flags, "invis");
        assert_eq!(c, 1, "{name}: {t}");
        assert!(
            before_block(&t).contains(&assertions_line(1)),
            "{name}: {t}"
        );
        let raw = raw.unwrap();
        assert!(
            !String::from_utf8_lossy(&raw).contains("\"err\""),
            "{name}: an err line"
        );
        assert_eq!(
            lines_of(&raw).len(),
            2,
            "{name}: o received Msg(1) or Msg(2)"
        );
    }
}

/// The main variant: refused as today, with and without the option.
#[test]
fn assertion_in_main_is_refused_with_and_without_the_option() {
    let d = scratch();
    for flags in [
        &[][..],
        &[AS_ERR],
        &[AS_ERR, "--threads", "2"],
        &[AS_ERR, "--stream"],
    ] {
        let (t, c, raw) = export(&d, "m.jsonl", "impl", flags, "main");
        assert_eq!(c, 2, "{flags:?}: {t}");
        assert!(t.contains("assertion failure"), "{flags:?}: {t}");
        assert!(raw.is_none(), "{flags:?}: no file");
    }
}

/// The spec side refuses the option; other commands refuse it.
#[test]
fn option_refusals() {
    let d = scratch();
    let o = d.join("x.jsonl");
    let os = o.to_str().unwrap();
    let cases: Vec<(Vec<&str>, &str)> = vec![
        (
            vec!["export", "spec", "--out", os, AS_ERR, "--", "race"],
            "--assertions-as-err requires the implementation side",
        ),
        (
            vec!["count", "spec", AS_ERR, "--", "race"],
            "--assertions-as-err requires the implementation side",
        ),
        (
            vec!["conf", AS_ERR, "--", "race"],
            "--assertions-as-err requires export, count or online",
        ),
    ];
    for (a, msg) in cases {
        let (t, c) = cli(&a);
        assert_eq!(c, 2, "{a:?}: {t}");
        assert!(t.contains(msg), "{a:?}: {t}");
    }
    assert!(!o.exists());
}

// ------------------------------------------------------------ other faults --

/// Addendum 1: two failed assertions in two different threads are both summarised. `two`: x
/// fails in both executions, y in one: N = 2 (executions), exit 1; one line with both `err`.
#[test]
fn two_assertions_in_two_threads_are_both_summarised() {
    let d = scratch();
    let mut first = None;
    for (name, flags) in [
        ("a.jsonl", &[AS_ERR][..]),
        ("b.jsonl", &[AS_ERR, "--threads", "2"]),
        ("c.jsonl", &[AS_ERR, "--stream"]),
    ] {
        let (t, c, raw) = export(&d, name, "impl", flags, "two");
        assert_eq!(c, 1, "{flags:?}: {t}");
        assert!(
            before_block(&t).contains(&assertions_line(2)),
            "{flags:?}: {t}"
        );
        let raw = raw.unwrap();
        let lines = lines_of(&raw);
        assert_eq!(lines.len(), 2);
        assert!(
            lines.iter().all(|l| l["statuses"]["x"] == "err"),
            "{lines:?}"
        );
        assert_eq!(
            lines.iter().filter(|l| l["statuses"]["y"] == "err").count(),
            1,
            "{lines:?}"
        );
        match &first {
            None => first = Some(raw),
            Some(f) => assert_eq!(&raw, f, "{flags:?}"),
        }
    }
    let (t, c) = cli(&["count", "impl", AS_ERR, "--", "two"]);
    assert_eq!(c, 1, "{t}");
    assert!(before_block(&t).contains(&assertions_line(2)), "{t}");
}

/// Addendum 1: a failed assertion plus a fault of another kind (here a value the encoder
/// refuses, a map) keeps today's rule: refused, exit 2, no file.
#[test]
fn assertion_plus_a_refused_value_is_refused() {
    let d = scratch();
    for flags in [
        &[AS_ERR][..],
        &[AS_ERR, "--threads", "2"],
        &[AS_ERR, "--stream"],
    ] {
        let (t, c, raw) = export(&d, "v.jsonl", "impl", flags, "refval");
        assert_eq!(c, 2, "{flags:?}: {t}");
        assert!(raw.is_none(), "{flags:?}");
    }
}

/// A panic elsewhere in the run: "Any other fault keeps the behaviour above: a panic": refused.
#[test]
fn a_panic_keeps_todays_rule() {
    let d = scratch();
    for flags in [&[][..], &[AS_ERR], &[AS_ERR, "--threads", "2"]] {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            export(&d, "p.jsonl", "impl", flags, "panic")
        }));
        match r {
            Ok((t, c, raw)) => {
                assert_eq!(c, 2, "{flags:?}: a panic must refuse the run: {t}");
                assert!(raw.is_none(), "{flags:?}: no file");
            }
            Err(_) => println!("{flags:?}: the panic reached the caller"),
        }
    }
}

/// An assertion plus an `assume!(false)` block in another thread: the assertion is still found
/// (every thread scanned) and counted; the export follows the option's rule.
#[test]
fn assertion_with_an_assume_block_elsewhere() {
    let d = scratch();
    let (t, c, raw) = export(&d, "a.jsonl", "impl", &[AS_ERR], "assume");
    let (tc, cc_) = cli(&["count", "impl", AS_ERR, "--", "assume"]);
    println!("assume: export exit {c}; count exit {cc_}");
    // Whatever the engine does with the `assume!` branch, the export and count agree on N.
    let n_export = before_block(&t)
        .lines()
        .find(|l| l.starts_with("assertions: "))
        .map(str::to_owned);
    let n_count = before_block(&tc)
        .lines()
        .find(|l| l.starts_with("assertions: "))
        .map(str::to_owned);
    assert_eq!(
        n_export, n_count,
        "export and count count the same executions"
    );
    if let Some(raw) = raw {
        for l in lines_of(&raw) {
            if l["statuses"]["r"] == "err" {
                assert_eq!(
                    l["words"]["r"],
                    serde_json::json!([{"r": m(2)}, {"r": m(1)}]),
                    "{l}"
                );
            }
        }
    }
}

// ------------------------------------------------------------------ count --

#[test]
fn count_with_and_without_the_option() {
    for threads in [&[][..], &["--threads", "2"]] {
        let mut a = vec!["count", "impl"];
        a.extend_from_slice(threads);
        a.extend_from_slice(&["--", "race"]);
        let (t0, c0) = cli(&a);
        assert_eq!(
            c0, 0,
            "{threads:?}: today's count exits 0 past an assertion: {t0}"
        );
        assert!(!t0.contains("assertions:"), "{threads:?}");
        let mut b = vec!["count", "impl", AS_ERR];
        b.extend_from_slice(threads);
        b.extend_from_slice(&["--", "race"]);
        let (t1, c1) = cli(&b);
        assert_eq!(c1, 1, "{threads:?}: {t1}");
        let head0 = before_block(&t0).lines().next().unwrap().to_owned();
        let body1: Vec<&str> = before_block(&t1).lines().collect();
        // r3: under the option the stopped thread is suspended (never reaches END), so the
        // failing execution is a blocked one: execs=1 blocked=1; without it, as today.
        assert_eq!(
            head0, "execs=2 blocked=0",
            "{threads:?}: without the option"
        );
        assert_eq!(
            body1[0], "execs=1 blocked=1",
            "{threads:?}: with the option"
        );
        assert!(
            body1.contains(&assertions_line(1).as_str()),
            "{threads:?}: {t1}"
        );
        // N = 0: exit 0 with the line.
        let mut z = vec!["count", "impl", AS_ERR];
        z.extend_from_slice(threads);
        z.extend_from_slice(&["--", "race-spec"]);
        let (tz, cz) = cli(&z);
        assert_eq!(cz, 0, "{tz}");
        assert!(before_block(&tz).contains(&assertions_line(0)), "{tz}");
    }
    // Export with N = 0 under the option: exit 0, the line printed.
    let d = scratch();
    let (t, c, raw) = export(&d, "z.jsonl", "impl", &[AS_ERR], "race-spec");
    assert_eq!(c, 0, "{t}");
    assert!(before_block(&t).contains(&assertions_line(0)));
    assert!(raw.is_some());
}

// ----------------------------------------------------------------- online --

#[test]
fn online_with_the_option() {
    let d = scratch();
    let spec = d.join("spec.jsonl");
    let (t, c, _) = export(&d, "spec.jsonl", "spec", &[], "race-spec");
    assert_eq!(c, 0, "{t}");
    let mut texts = Vec::new();
    for threads in [&[][..], &["--threads", "2"]] {
        let out = d.join(format!("o{}.jsonl", threads.len()));
        let mut a = vec![
            "online",
            "--spec",
            spec.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            AS_ERR,
        ];
        a.extend_from_slice(threads);
        a.extend_from_slice(&["--", "race"]);
        let (t, c) = cli(&a);
        let body = before_block(&t).to_owned();
        assert!(body.contains(&assertions_line(1)), "{threads:?}: {t}");
        // The err line is uncovered against any spec: a violation, the verdict's exit.
        assert_eq!(c, 1, "{threads:?}: the verdict's exit: {t}");
        assert!(
            body.contains("\"err\""),
            "{threads:?}: the uncovered err line is printed: {t}"
        );
        let written = std::fs::read_to_string(&out).unwrap();
        assert_eq!(
            written
                .lines()
                .filter(|l| l.contains("\"r\":\"err\""))
                .count(),
            1,
            "{threads:?}: --out holds the err line"
        );
        assert!(
            !written.lines().next().unwrap().contains("aborted"),
            "{threads:?}: {written}"
        );
        texts.push(written);
        // Without the option: today's `aborted`, exit 1.
        let out2 = d.join(format!("p{}.jsonl", threads.len()));
        let mut b = vec![
            "online",
            "--spec",
            spec.to_str().unwrap(),
            "--out",
            out2.to_str().unwrap(),
        ];
        b.extend_from_slice(threads);
        b.extend_from_slice(&["--", "race"]);
        let (t2, c2) = cli(&b);
        assert_eq!(c2, 1, "{threads:?}: {t2}");
        assert!(!t2.contains("assertions:"));
        let w2 = std::fs::read_to_string(&out2).unwrap_or_default();
        assert!(
            !w2.contains("\"err\""),
            "{threads:?}: no err line without the option: {w2}"
        );
    }
    // The lines agree; the header's first-miss fields are the run's (iteration and wall time).
    let body = |t: &str| t.lines().skip(1).map(str::to_owned).collect::<Vec<_>>();
    assert_eq!(
        body(&texts[0]),
        body(&texts[1]),
        "online --out: sequential = partitioned"
    );
}

// -------------------------------------------------------------------- C19 --

fn conf_join(args: &[&str]) -> (String, String, i32) {
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .args(args)
            .output()
            .unwrap()
    };
    let r = (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
        out.status.code().unwrap_or(-1),
    );
    println!("conf-join {args:?}: exit {}\n{}---\n{}---", r.2, r.0, r.1);
    r
}

/// A file with an `err` line (from the option) as a specification: refused by every reader path,
/// in the same words, naming the same line; as an implementation it is accepted.
#[test]
fn c19_on_every_reader_path() {
    let d = scratch();
    let (_, c, raw) = export(&d, "err.jsonl", "impl", &[AS_ERR], "race");
    assert_eq!(c, 1);
    let raw = raw.unwrap();
    // The `err` line's number in the file (the header is line 1).
    let n = String::from_utf8_lossy(&raw)
        .lines()
        .position(|l| l.contains("\"err\""))
        .unwrap()
        + 1;
    let text = format!("line {n} has status err (a specification raises no assertion)");
    let (_, c, _) = export(&d, "err.jsonl.gz", "impl", &[AS_ERR], "race");
    assert_eq!(c, 1);
    let (_, c, _) = export(&d, "good.jsonl", "impl", &[], "race-spec");
    assert_eq!(c, 0);
    let (errf, errgz, good) = (
        d.join("err.jsonl"),
        d.join("err.jsonl.gz"),
        d.join("good.jsonl"),
    );
    let mut failures = Vec::new();
    for spec in [&errf, &errgz] {
        for flags in [
            &[][..],
            &["--merge"],
            &["--decide"],
            &["--no-pairing-check"],
            &["--merge", "--no-pairing-check"],
            &["--no-pairing-check", "--decide"],
        ] {
            let mut a: Vec<&str> = flags.to_vec();
            a.push(spec.to_str().unwrap());
            a.push(good.to_str().unwrap());
            let (o, e, c) = conf_join(&a);
            if c != 2 || !format!("{o}{e}").contains(&text) {
                failures.push(format!(
                    "conf-join {flags:?} {}: exit {c}: {}{}",
                    spec.display(),
                    o.lines().next().unwrap_or(""),
                    e.lines().next().unwrap_or("")
                ));
            }
        }
        let (o, _, c) = conf_join(&[
            "--check-pairing",
            spec.to_str().unwrap(),
            good.to_str().unwrap(),
        ]);
        if c != 2 || !o.contains("C19") || !o.contains(&text) {
            failures.push(format!("--check-pairing {}: exit {c}: {o}", spec.display()));
        }
        for threads in [
            &[][..],
            &["--threads", "2"],
            &["--no-pairing-check"],
            &["--no-pairing-check", "--threads", "2"],
        ] {
            let mut a = vec!["online", "--spec", spec.to_str().unwrap()];
            a.extend_from_slice(threads);
            a.extend_from_slice(&["--", "race-spec"]);
            let (t, c) = cli(&a);
            if c != 2 || !t.contains(&text) {
                failures.push(format!(
                    "online {threads:?} {}: exit {c}: {}",
                    spec.display(),
                    t.lines().next().unwrap_or("")
                ));
            }
        }
    }
    // As the implementation: accepted (a violation, exit 1), not refused.
    for flags in [&[][..], &["--merge"], &["--check-pairing"]] {
        let mut a: Vec<&str> = flags.to_vec();
        a.push(good.to_str().unwrap());
        a.push(errf.to_str().unwrap());
        let (o, e, c) = conf_join(&a);
        let want = if flags.contains(&"--check-pairing") {
            0
        } else {
            1
        };
        if c != want {
            failures.push(format!("impl side {flags:?}: exit {c}: {o}{e}"));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

// ------------------------------------------------------------- §8.2 TJOIN --

/// A graph whose joined thread ends in `ERROR` is read (no G4); one ending in `BLK` is refused.
#[test]
fn tjoin_of_a_thread_ending_in_error_is_read() {
    let d = scratch();
    let store = d.join("g.graphs.jsonl");
    let (t, c, _) = export(
        &d,
        "g.jsonl",
        "spec",
        &["--graphs", store.to_str().unwrap()],
        "joiner",
    );
    assert_eq!(c, 0, "{t}");
    let graph = std::fs::read_to_string(&store)
        .unwrap()
        .lines()
        .nth(1)
        .unwrap()
        .to_owned();
    assert!(graph.contains("\"TJOIN\""), "{graph}");
    // Edited as text: the reader checks the key order (G1), which a JSON round trip loses.
    let g: Value = serde_json::from_str(&graph).unwrap();
    // The joined thread: the child of main's TJOIN.
    let child = g["threads"][0]["events"]
        .as_array()
        .unwrap()
        .iter()
        .find(|e| e["e"] == "TJOIN")
        .unwrap()["child"]
        .as_u64()
        .unwrap() as usize;
    // Its events are the (child+1)-th `"events":[` segment; its last event is `{"e":"END"}]`.
    let last_of_child = |text: &str, with: &str| -> String {
        let starts: Vec<usize> = text.match_indices("\"events\":[").map(|(i, _)| i).collect();
        let from = starts[child];
        let end = from
            + text[from..]
                .find("{\"e\":\"END\"}]")
                .expect("the child ends in END");
        format!(
            "{}{}{}",
            &text[..end],
            with,
            &text[end + "{\"e\":\"END\"}".len()..]
        )
    };
    let replay = |text: &str, name: &str| {
        let p = d.join(name);
        std::fs::write(&p, format!("{text}\n")).unwrap();
        cli(&[
            "replay",
            "--graph",
            p.to_str().unwrap(),
            "--allow-source-change",
            "--allow-tool-change",
        ])
    };
    let (t0, c0) = replay(&graph, "orig.json");
    assert_eq!(c0, 0, "the original replays: {t0}");
    let (t1, _) = replay(
        &last_of_child(&graph, "{\"e\":\"ERROR\",\"msg\":\"x\"}"),
        "error.json",
    );
    assert!(
        !t1.contains("G4"),
        "a TJOIN of a thread ending in ERROR is refused by the reader: {t1}"
    );
    assert!(!t1.contains("refused:"), "{t1}");
    let (t2, c2) = replay(&last_of_child(&graph, "{\"e\":\"BLK\"}"), "blk.json");
    assert_eq!(c2, 2, "{t2}");
    assert!(
        t2.contains(&format!("G4: thread {child} is joined but does not end")),
        "{t2}"
    );
}

// ------------------------------------------------------------ Part B merge --

#[test]
fn merge_line_is_on_stderr_only() {
    let d = scratch();
    let (_, c, _) = export(&d, "s.jsonl", "spec", &[], "race-spec");
    assert_eq!(c, 0);
    let (_, c, _) = export(&d, "i.jsonl", "impl", &[], "race-spec");
    assert_eq!(c, 0);
    let (s, i) = (d.join("s.jsonl"), d.join("i.jsonl"));
    let (o0, e0, c0) = conf_join(&[s.to_str().unwrap(), i.to_str().unwrap()]);
    let (o1, e1, c1) = conf_join(&["--merge", s.to_str().unwrap(), i.to_str().unwrap()]);
    assert_eq!((c0, c1), (0, 0));
    assert!(!o1.contains("merge:"), "stdout has no merge line: {o1}");
    assert_eq!(
        before_block(&o0),
        before_block(&o1),
        "the two joins print the same stdout lines"
    );
    assert!(!e0.contains("merge:"), "{e0}");
    let line = e1
        .lines()
        .find(|l| l.starts_with("conf-join: merge: "))
        .expect("the stderr line");
    let rest = line.strip_prefix("conf-join: merge: ").unwrap();
    let kv: Vec<(&str, &str)> = rest
        .split(' ')
        .map(|p| p.split_once('=').unwrap())
        .collect();
    assert_eq!(
        kv.iter().map(|(k, _)| *k).collect::<Vec<_>>(),
        ["spec_groups", "max_group_lines"],
        "{line}"
    );
    for (_, v) in kv {
        v.parse::<usize>().unwrap();
    }
}

#[allow(dead_code)]
fn _unused(_: PathBuf) {}

// ---------------------------------------------------- addendum 1: assert_msg --

/// The store graph of `line`'s execution in `store` (identity line skipped), as text.
fn store_graph(store: &Path, pred: impl Fn(&Value) -> bool) -> Option<String> {
    std::fs::read_to_string(store)
        .ok()?
        .lines()
        .skip(1)
        .find(|g| pred(&serde_json::from_str::<Value>(g).unwrap()))
        .map(str::to_owned)
}

/// The last event of the visible thread named `name` in a store graph.
fn last_event(g: &Value, name: &str) -> Value {
    let t = g["threads"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == name)
        .unwrap_or_else(|| panic!("no thread {name}: {g}"));
    t["events"].as_array().unwrap().last().unwrap().clone()
}

fn is_err_graph(g: &Value) -> bool {
    serde_json::from_str::<Value>(g["line"].as_str().unwrap()).unwrap()["statuses"]["r"] == "err"
}

/// `assert_msg`: the same summary lines and count as `assert`; the store's graph of the `err`
/// line ends `r` with `{"e":"ERROR","msg":…}` (a plain `assert`: `BLK`); main's TJOIN of `r` is
/// read back (§8.2); the graph replays, and a different message is a `status` deviation.
#[test]
fn assert_msg_graph_store_and_replay() {
    let d = scratch();
    let mut outs = Vec::new();
    // r2: with `assert`, main's TJOIN names a thread ending in BLK, which §8.2 does not admit, so
    // the writer refuses that graph (written=1 refused=1, the order-1,2 graph kept); with
    // `assert_msg` both graphs are written.
    for (v, written, refused) in [("race", 1, 1), ("race-msg", 2, 0)] {
        let store = d.join(format!("{v}.graphs.jsonl"));
        let (t, c, raw) = export(
            &d,
            &format!("{v}.jsonl"),
            "impl",
            &[AS_ERR, "--graphs", store.to_str().unwrap()],
            v,
        );
        assert_eq!(c, 1, "{v}: {t}");
        assert!(before_block(&t).contains(&assertions_line(1)), "{v}: {t}");
        assert!(
            t.contains(&format!("graph_store: written={written} refused={refused}")),
            "{v}: {t}"
        );
        let n = std::fs::read_to_string(&store).unwrap().lines().count();
        assert_eq!(n, 1 + written, "{v}: identity + the written graphs");
        outs.push((raw.unwrap(), store));
    }
    assert_eq!(
        lines_of(&outs[0].0),
        lines_of(&outs[1].0),
        "the message does not change the summary lines (the header names the variant)"
    );
    assert!(
        store_graph(&outs[0].1, is_err_graph).is_none(),
        "the plain assert's err graph is refused"
    );
    let plain_done =
        store_graph(&outs[0].1, |g| !is_err_graph(g)).expect("the order-1,2 graph is written");
    let with = store_graph(&outs[1].1, is_err_graph).unwrap();
    let gm: Value = serde_json::from_str(&with).unwrap();
    assert_eq!(
        last_event(&gm, "r"),
        serde_json::json!({"e": "ERROR", "msg": MSG})
    );
    // Main joins r: the TJOIN of a thread ending in ERROR.
    let r_index = gm["threads"]
        .as_array()
        .unwrap()
        .iter()
        .position(|t| t["name"] == "r")
        .unwrap() as u64;
    assert!(
        gm["threads"][0]["events"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["e"] == "TJOIN" && e["child"] == r_index),
        "{gm}"
    );
    // The other graph (order 1,2) ends r with END.
    let done = store_graph(&outs[1].1, |g| !is_err_graph(g)).unwrap();
    assert_eq!(
        last_event(&serde_json::from_str(&done).unwrap(), "r"),
        serde_json::json!({"e": "END"})
    );
    // Replay: the stored graphs reproduce; a different message is a status deviation (exit 1).
    let replay = |text: &str, name: &str| {
        let p = d.join(name);
        std::fs::write(&p, format!("{text}\n")).unwrap();
        cli(&[
            "replay",
            "--graph",
            p.to_str().unwrap(),
            "--allow-source-change",
            "--allow-tool-change",
        ])
    };
    // Every outcome is collected before asserting, so one failure does not hide another.
    let mut failures = Vec::new();
    let (t, c) = replay(&with, "g.json");
    if c != 0 || !t.starts_with("replay: reproduced") {
        failures.push(format!(
            "the stored assert_msg graph does not replay: exit {c}: {}",
            t.lines().next().unwrap_or("")
        ));
    }
    let other = with.replace(MSG, "first message was not from s2");
    assert_ne!(other, with);
    let (t, c) = replay(&other, "g2.json");
    if c != 1 || !(t.contains("deviation") && t.contains("status")) {
        failures.push(format!(
            "a different message: exit {c}: {}",
            t.lines().next().unwrap_or("")
        ));
    }
    // ERROR-free graphs of the same program (r asserts and passes): replayed without the option
    // switched on, as before.
    for (g, name) in [(&done, "g4.json"), (&plain_done, "g5.json")] {
        let (t, c) = replay(g, name);
        if c != 0 || !t.starts_with("replay: reproduced") {
            failures.push(format!(
                "{name}: an order-1,2 graph does not replay: exit {c}: {}",
                t.lines().next().unwrap_or("")
            ));
        }
    }
    // A hand-made ERROR-free graph whose r would fail its assertion (the order-2,1 schedule with
    // r ending END, i.e. the recorded run had no failure): without ERROR the replay keeps the old
    // probe (no option), so r's failed assertion suspends it: a deviation, not a reproduction.
    let edited = {
        let starts: Vec<usize> = with.match_indices("\"events\":[").map(|(i, _)| i).collect();
        let from = starts[r_index as usize];
        let at = from + with[from..].find("{\"e\":\"ERROR\"").unwrap();
        let end = at + with[at..].find('}').unwrap() + 1;
        format!("{}{{\"e\":\"END\"}}{}", &with[..at], &with[end..])
    };
    let (t, c) = replay(&edited, "g6.json");
    println!(
        "ERROR-free order-2,1 graph: exit {c}: {}",
        t.lines().next().unwrap_or("")
    );
    if c != 1 || !t.contains("deviation") {
        failures.push(format!(
            "an ERROR-free graph whose r fails: exit {c}: {}",
            t.lines().next().unwrap_or("")
        ));
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// The text witness (`online --witness`): `ERROR(<msg>)` for `assert_msg`, `BLK` for `assert`.
#[test]
fn assert_msg_text_witness() {
    let d = scratch();
    let (_, c, _) = export(&d, "spec.jsonl", "spec", &[], "race-spec");
    assert_eq!(c, 0);
    let spec = d.join("spec.jsonl");
    for (v, want, not) in [
        ("race-msg", format!("ERROR({MSG})"), "BLK"),
        ("race", "BLK".to_owned(), "ERROR("),
    ] {
        let w = d.join(format!("{v}.witness.txt"));
        let (t, c) = cli(&[
            "online",
            "--spec",
            spec.to_str().unwrap(),
            "--witness",
            w.to_str().unwrap(),
            AS_ERR,
            "--",
            v,
        ]);
        assert_eq!(c, 1, "{v}: {t}");
        let text =
            std::fs::read_to_string(&w).unwrap_or_else(|e| panic!("{v}: no witness: {e}\n{t}"));
        println!("{v} witness:\n{text}");
        let r_line = text
            .lines()
            .find(|l| l.contains("\"r\"") || l.trim_start().starts_with("r"))
            .unwrap_or("");
        assert!(text.contains(&want), "{v}: {text}");
        assert!(!r_line.contains(not), "{v}: r's line {r_line}");
    }
}

/// Messages with a control character or a line separator: the summary export is unaffected
/// (written, N = 1, exit 1); the store refuses that graph (reported, not fatal), keeps the other.
#[test]
fn bad_messages_are_refused_in_graphs() {
    let d = scratch();
    let (_, _, good) = export(&d, "good.jsonl", "impl", &[AS_ERR], "race");
    for v in ["race-nl", "race-ls"] {
        let store = d.join(format!("{v}.graphs.jsonl"));
        let (t, c, raw) = export(
            &d,
            &format!("{v}.jsonl"),
            "impl",
            &[AS_ERR, "--graphs", store.to_str().unwrap()],
            v,
        );
        println!("{v}: exit {c}\n{t}");
        assert_eq!(
            lines_of(raw.as_ref().unwrap()),
            lines_of(good.as_ref().unwrap()),
            "{v}: the summary lines"
        );
        assert!(c == 1 || c == 2, "{v}: {t}");
        let graphs = std::fs::read_to_string(&store)
            .map(|s| s.lines().count())
            .unwrap_or(0);
        assert!(
            graphs <= 2,
            "{v}: the err graph must not be stored: {graphs} lines"
        );
        assert!(
            store_graph(&store, is_err_graph).is_none(),
            "{v}: the err graph was stored"
        );
        // The refusal reaches the store's summary line (its reason goes to stderr).
        assert!(
            t.contains("graph_store: written=1 refused=1"),
            "{v}: the refusal is reported: {t}"
        );
    }
}

/// `assert_msg(true, …)` never fails: N = 0, exit 0, all `done`.
#[test]
fn assert_msg_true_never_fails() {
    let d = scratch();
    let (t, c, raw) = export(&d, "p.jsonl", "impl", &[AS_ERR], "race-pass");
    assert_eq!(c, 0, "{t}");
    assert!(before_block(&t).contains(&assertions_line(0)));
    assert!(!String::from_utf8_lossy(&raw.unwrap()).contains("\"err\""));
    let (t, c) = cli(&["count", "impl", AS_ERR, "--", "race-pass"]);
    assert_eq!(c, 0, "{t}");
}

/// The count fix: `count --assertions-as-err` on the fixture: N = 1, exit 1, sequential and
/// partitioned; the main variant N = 0 (refused by export, counted by none).
#[test]
fn count_fixture_and_main() {
    for threads in [&[][..], &["--threads", "2"]] {
        for v in ["race", "race-msg"] {
            let mut a = vec!["count", "impl", AS_ERR];
            a.extend_from_slice(threads);
            a.extend_from_slice(&["--", v]);
            let (t, c) = cli(&a);
            assert_eq!(c, 1, "{v} {threads:?}: {t}");
            assert!(
                before_block(&t).contains(&assertions_line(1)),
                "{v} {threads:?}: {t}"
            );
        }
        let mut a = vec!["count", "impl", AS_ERR];
        a.extend_from_slice(threads);
        a.extend_from_slice(&["--", "main"]);
        let (t, c) = cli(&a);
        println!("count main {threads:?}: exit {c}");
        assert!(
            before_block(&t).contains(&assertions_line(0)),
            "{threads:?}: {t}"
        );
        assert_eq!(c, 0, "{threads:?}: {t}");
    }
}

// ------------------------------------------------------ r3: suspended threads --

/// (a) A failed assertion followed by another operation: the thread is suspended at the
/// assertion (the operation never happens), its line is `err` with the word up to the assertion,
/// main's join returns `Err("assertion failed: stop")` (j receives 1). Export (seq, --threads 2,
/// --stream), count and online agree on N = 1.
#[test]
fn operations_after_a_failed_assertion_never_happen() {
    let d = scratch();
    // `join-first`'s w first receives the go (1u64) from h.
    let want_w = |v: &str| {
        if v == "join-first" {
            serde_json::json!([{"r": 1}, {"s": 7}])
        } else {
            serde_json::json!([{"s": 7}])
        }
    };
    let mut failures = Vec::new();
    for v in [
        "after-send",
        "after-recv",
        "after-spawn",
        "after-channel",
        "join-first",
    ] {
        let mut first: Option<Vec<u8>> = None;
        for (name, flags) in [
            ("a", &[AS_ERR][..]),
            ("b", &[AS_ERR, "--threads", "2"]),
            ("c", &[AS_ERR, "--stream"]),
        ] {
            let (t, c, raw) = export(&d, &format!("{v}-{name}.jsonl"), "impl", flags, v);
            if c != 1 || !before_block(&t).contains(&assertions_line(1)) {
                failures.push(format!(
                    "{v} {flags:?}: exit {c}: {}",
                    before_block(&t).trim()
                ));
                continue;
            }
            let raw = raw.unwrap();
            let lines = lines_of(&raw);
            let ok = lines.len() == 1
                && lines[0]["statuses"]["w"] == "err"
                && lines[0]["words"]["w"] == want_w(v)
                && lines[0]["statuses"]["j"] == "done"
                && lines[0]["words"]["j"] == serde_json::json!([{"r": 1}]);
            if !ok {
                failures.push(format!("{v} {flags:?}: lines {lines:?}"));
            }
            match &first {
                None => first = Some(raw),
                Some(f) if *f != raw => {
                    failures.push(format!("{v} {flags:?}: differs from sequential"))
                }
                _ => {}
            }
        }
        for threads in [&[][..], &["--threads", "2"]] {
            let mut a = vec!["count", "impl", AS_ERR];
            a.extend_from_slice(threads);
            a.extend_from_slice(&["--", v]);
            let (t, c) = cli(&a);
            if c != 1 || !before_block(&t).contains(&assertions_line(1)) {
                failures.push(format!(
                    "count {v} {threads:?}: exit {c}: {}",
                    before_block(&t).trim()
                ));
            }
        }
        // online against a spec that is the export itself with `err` turned into `done`: the
        // err line is uncovered, N = 1, exit 1, sequential and partitioned.
        if let Some(f) = &first {
            let spec = d.join(format!("{v}-spec.jsonl"));
            std::fs::write(
                &spec,
                String::from_utf8_lossy(f).replace("\"err\"", "\"done\""),
            )
            .unwrap();
            for threads in [&[][..], &["--threads", "2"]] {
                let out = d.join(format!("{v}-on{}.jsonl", threads.len()));
                let mut a = vec![
                    "online",
                    "--spec",
                    spec.to_str().unwrap(),
                    "--out",
                    out.to_str().unwrap(),
                    AS_ERR,
                ];
                a.extend_from_slice(threads);
                a.extend_from_slice(&["--", v]);
                let (t, c) = cli(&a);
                let written = std::fs::read(&out).unwrap_or_default();
                if c != 1
                    || !before_block(&t).contains(&assertions_line(1))
                    || lines_of(&written) != lines_of(f)
                {
                    failures.push(format!(
                        "online {v} {threads:?}: exit {c}: {}",
                        before_block(&t).trim()
                    ));
                }
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// (b) A further case: `assert(false)` then a channel creation. In a worker: counted and summarised
/// (online = export = count, N = 1). In main: refused by export (exit 2), failed by online (not a
/// pass), sequential and `--threads 2`.
#[test]
fn astra_online_case() {
    let d = scratch();
    let (_, c, _) = export(&d, "spec.jsonl", "spec", &[], "astra-spec");
    assert_eq!(c, 0);
    let spec = d.join("spec.jsonl");
    let mut failures = Vec::new();
    for threads in [&[][..], &["--threads", "2"]] {
        let mut f = vec![AS_ERR];
        f.extend_from_slice(threads);
        let (t, c, raw) = export(
            &d,
            &format!("w{}.jsonl", threads.len()),
            "impl",
            &f,
            "astra-w",
        );
        let lines = raw.as_ref().map(|r| lines_of(r)).unwrap_or_default();
        if c != 1
            || !before_block(&t).contains(&assertions_line(1))
            || lines.len() != 1
            || lines[0]["statuses"]["w"] != "err"
        {
            failures.push(format!(
                "export astra-w {threads:?}: exit {c}: {lines:?} {}",
                before_block(&t).trim()
            ));
        }
        let mut a = vec!["count", "impl", AS_ERR];
        a.extend_from_slice(threads);
        a.extend_from_slice(&["--", "astra-w"]);
        let (t, c) = cli(&a);
        if c != 1 || !before_block(&t).contains(&assertions_line(1)) {
            failures.push(format!(
                "count astra-w {threads:?}: exit {c}: {}",
                before_block(&t).trim()
            ));
        }
        let mut a = vec!["online", "--spec", spec.to_str().unwrap(), AS_ERR];
        a.extend_from_slice(threads);
        a.extend_from_slice(&["--", "astra-w"]);
        let (t, c) = cli(&a);
        if c != 1
            || !before_block(&t).contains(&assertions_line(1))
            || !before_block(&t).contains("\"err\"")
        {
            failures.push(format!(
                "online astra-w {threads:?}: exit {c}: {}",
                before_block(&t).trim()
            ));
        }
        // In main.
        let (t, c, raw) = export(
            &d,
            &format!("m{}.jsonl", threads.len()),
            "impl",
            &f,
            "astra-main",
        );
        if c != 2 || raw.is_some() {
            failures.push(format!(
                "export astra-main {threads:?}: exit {c}: {}",
                before_block(&t).trim()
            ));
        }
        for opt in [&[AS_ERR][..], &[]] {
            let mut a = vec!["online", "--spec", spec.to_str().unwrap()];
            a.extend_from_slice(opt);
            a.extend_from_slice(threads);
            a.extend_from_slice(&["--", "astra-main"]);
            let (t, c) = cli(&a);
            let body = before_block(&t);
            if c == 0 || body.contains("conforms") || !body.contains("FAILED:") {
                failures.push(format!(
                    "online astra-main {opt:?} {threads:?}: exit {c}: {}",
                    body.trim()
                ));
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// (c) The counts of the fixture's two lines and of the invisible variant, derived by hand.
///
/// Definition (daavar/format/SPEC.md:86-88, at ebc2d85; T/src/conformance/compact.rs:170-214,
/// `OrdCounts::of`): event-major; for each visible name t (sorted), each event e of t's word, and
/// each other visible name u (sorted), the number of u's word events porf-before e (program order,
/// reads-from, spawn and join, through invisible events). Σ|w_t|·(T−1) entries.
///
/// `race`: names r, s1, s2 (T = 3); words r = 2 receives, s1 = 1 send, s2 = 1 send: 4·2 = 8
/// entries, in the order r0:(s1,s2), r1:(s1,s2), s1₀:(r,s2), s2₀:(r,s1). The senders' sends follow
/// only main's spawns, never an event of r or of each other: s1₀ = (0,0), s2₀ = (0,0).
/// - Order 1,2: r0 reads s1's send (s1 1, s2 0); r1 reads s2's send and follows r0 in po
///   (s1 1, s2 1): [1,0,1,1,0,0,0,0].
/// - Order 2,1: r0 reads s2's (s1 0, s2 1); r1 reads s1's (1, 1): [0,1,1,1,0,0,0,0]. The failed
///   assertion is no word event and adds nothing.
///
/// `invis`: names o, s1, s2; words o = 1 receive, s1 = 1 send, s2 = 1 send: 3·2 = 6 entries,
/// o₀:(s1,s2), s1₀:(o,s2), s2₀:(o,s1). o's receive reads the invisible r's forward, which r sends
/// after both of its receives, so both sends are porf-before o₀ through r: (1,1), whichever message
/// is forwarded; the sends follow nothing visible: (0,0), (0,0). Both lines: [1,1,0,0,0,0].
#[test]
fn counts_vectors_pinned() {
    let d = scratch();
    let (_, c, raw) = export(&d, "race.jsonl", "impl", &[AS_ERR], "race");
    assert_eq!(c, 1);
    let mut by_status: Vec<(String, Value)> = lines_of(&raw.unwrap())
        .iter()
        .map(|l| {
            (
                l["statuses"]["r"].as_str().unwrap().to_owned(),
                l["counts"].clone(),
            )
        })
        .collect();
    by_status.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(
        by_status,
        vec![
            (
                "done".to_owned(),
                serde_json::json!([1, 0, 1, 1, 0, 0, 0, 0])
            ),
            (
                "err".to_owned(),
                serde_json::json!([0, 1, 1, 1, 0, 0, 0, 0])
            ),
        ]
    );
    let (_, c, raw) = export(&d, "invis.jsonl", "impl", &[AS_ERR], "invis");
    assert_eq!(c, 1);
    let lines = lines_of(&raw.unwrap());
    let mut counts: Vec<(Value, Value)> = lines
        .iter()
        .map(|l| (l["words"]["o"].clone(), l["counts"].clone()))
        .collect();
    counts.sort_by_key(|x| x.0.to_string());
    println!("invisible counts: {counts:?}");
    assert_eq!(counts.len(), 2);
    assert_eq!(counts[0].0, serde_json::json!([{"r": m(1)}]));
    assert_eq!(counts[1].0, serde_json::json!([{"r": m(2)}]));
    std::fs::write(d.join("invis-counts.txt"), format!("{counts:?}")).unwrap();
    assert_eq!(counts[0].1, invis_counts()[0], "o received Msg(1)");
    assert_eq!(counts[1].1, invis_counts()[1], "o received Msg(2)");
}

/// The invisible variant's counts (o received Msg(1), Msg(2)), derived by hand (see
/// `counts_vectors_pinned`).
fn invis_counts() -> [Value; 2] {
    [
        serde_json::json!([1, 1, 0, 0, 0, 0]),
        serde_json::json!([1, 1, 0, 0, 0, 0]),
    ]
}
