//! `JoinReport::print_to` streams `render()`'s text (conf-join's report is no
//! longer built whole). Tested from the change's description: byte identity with `render()` for
//! every line kind; the first write error is returned and writing stops; conf-join's stdout is
//! the report, then the measurement block.
//!
//! Programs (visible `v`, which sends itself values chosen by nondet):
//! - `spec`: 1 or 2. `impl`: 1, 2 or 3 (3 is uncovered: a violation, decide finds a witness).
//! - `bits`: 12 nondet bits, 4096 lines (all uncovered against `spec`): a report far larger
//!   than the writer's buffer.
mod wg_common;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use traceforge::conformance::{
    conf_join, conf_join_decide, conf_join_merge, conf_join_merge_decide, write_join_witnesses,
    JoinReport, WitnessJoinOpts,
};
use traceforge::program::{run_cli, Program};
use wg_common::*;

fn body(variant: &str) {
    match variant {
        "spec" => {
            named("v", || {
                let x: u32 = if traceforge::nondet() { 2 } else { 1 };
                traceforge::send_msg(me(), x);
            });
        }
        "impl" => {
            named("v", || {
                let x: u32 = if traceforge::nondet() {
                    3
                } else if traceforge::nondet() {
                    2
                } else {
                    1
                };
                traceforge::send_msg(me(), x);
            });
        }
        "bits" => {
            named("v", || {
                for _ in 0..12 {
                    traceforge::send_msg(me(), 10u32 + traceforge::nondet() as u32);
                }
            });
        }
        other => panic!("no variant {other}"),
    }
}

fn program() -> Program<'static> {
    Program {
        visible: &|_| vec!["v".to_owned()],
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

fn export(dir: &Path, name: &str, side: &str, variant: &str, graphs: bool) -> PathBuf {
    let out = dir.join(name);
    let store = dir.join(format!("{name}.graphs.jsonl"));
    let mut a: Vec<String> = ["export", side, "--out", out.to_str().unwrap()]
        .iter()
        .map(|s| s.to_string())
        .collect();
    if graphs {
        a.push("--graphs".into());
        a.push(store.to_str().unwrap().into());
    }
    a.push("--".into());
    a.push(variant.into());
    let (t, c) = run_cli(&program(), &a);
    assert_eq!(c, 0, "{t}");
    out
}

fn streamed(r: &JoinReport) -> Vec<u8> {
    let mut v = Vec::new();
    r.print_to(&mut v).unwrap();
    v
}

fn same(r: &JoinReport, what: &str) -> String {
    let text = r.render();
    assert_eq!(
        String::from_utf8(streamed(r)).unwrap(),
        text,
        "{what}: print_to != render"
    );
    text
}

struct Files {
    dir: PathBuf,
    spec: PathBuf,
    imp: PathBuf,
    bits: PathBuf,
    bounded: PathBuf,
}

fn files() -> Files {
    let dir = scratch();
    let spec = export(&dir, "spec.jsonl", "spec", "spec", true);
    let imp = export(&dir, "impl.jsonl", "impl", "impl", true);
    let bits = export(&dir, "bits.jsonl", "impl", "bits", false);
    // The implementation as a `bounded` file: the verdict's `(partial)` label.
    let bounded = dir.join("bounded.jsonl");
    let t = std::fs::read_to_string(&imp).unwrap().replacen(
        "\"enumeration\":\"complete\"",
        "\"enumeration\":\"bounded\"",
        1,
    );
    std::fs::write(&bounded, t).unwrap();
    Files {
        dir,
        spec,
        imp,
        bits,
        bounded,
    }
}

// ------------------------------------------------------------- byte identity --

#[test]
fn print_to_equals_render_for_every_line_kind() {
    let f = files();
    let mut seen = String::new();
    let cases: Vec<(&str, JoinReport)> = vec![
        ("conforms", conf_join(&f.spec, &f.spec).unwrap()),
        ("violation", conf_join(&f.spec, &f.imp).unwrap()),
        (
            "decide",
            conf_join_decide(&f.spec, &f.imp, 100_000).unwrap(),
        ),
        ("merge", conf_join_merge(&f.spec, &f.imp).unwrap()),
        (
            "merge decide",
            conf_join_merge_decide(&f.spec, &f.imp, 100_000).unwrap(),
        ),
        ("bounded impl", conf_join(&f.spec, &f.bounded).unwrap()),
        ("many uncovered", conf_join(&f.spec, &f.bits).unwrap()),
        (
            "many uncovered, merge",
            conf_join_merge(&f.spec, &f.bits).unwrap(),
        ),
    ];
    for (what, r) in &cases {
        seen.push_str(&same(r, what));
    }
    // The graph lines of `--witness-dir`.
    for merge in [false, true] {
        let mut r = if merge {
            conf_join_merge_decide(&f.spec, &f.imp, 100_000).unwrap()
        } else {
            conf_join_decide(&f.spec, &f.imp, 100_000).unwrap()
        };
        let o = WitnessJoinOpts {
            dir: f.dir.join(format!("w-{merge}")),
            impl_graphs: None,
            spec_graphs: None,
            limit: None,
            nearest: 3,
            merge,
        };
        write_join_witnesses(&mut r, &f.spec, &f.imp, &o).unwrap();
        seen.push_str(&same(&r, "witness-dir"));
    }
    // The line kinds were all exercised.
    for kind in [
        "spec: ",
        "impl: ",
        "verdict: conforms",
        "verdict: violation",
        " (partial)",
        "uncovered: ",
        "decide: ",
        "  decide: ",
        "  witness: ",
        "  graph: ",
    ] {
        assert!(
            seen.contains(kind),
            "no `{kind}` line was compared:\n{seen}"
        );
    }
    // `--merge`'s statistics line is not part of the report (P5 amendment 1, Part B): it is
    // `merge_note`, which conf-join prints to stderr. Every merge report has it, no other does,
    // and no rendered report holds it.
    for (what, r) in &cases {
        let note = r.merge_note();
        if what.contains("merge") {
            assert!(
                note.as_deref()
                    .is_some_and(|n| n.starts_with("merge: spec_groups=")),
                "{what}: {note:?}"
            );
        } else {
            assert_eq!(note, None, "{what}");
        }
        assert!(
            !r.render().contains("merge: "),
            "{what}: the merge line in the report"
        );
    }
    let big = cases
        .iter()
        .find(|(w, _)| *w == "many uncovered")
        .unwrap()
        .1
        .render();
    assert!(
        big.len() > 64 << 10,
        "the large report is {} bytes",
        big.len()
    );
}

// --------------------------------------------------------------- write errors --

/// A writer that accepts `budget` bytes, then fails every call (or only the first, `once`).
struct Failing {
    budget: usize,
    once: bool,
    written: Vec<u8>,
    calls_after_error: usize,
    failed: bool,
}

impl Write for Failing {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if self.failed {
            self.calls_after_error += 1;
            if self.once {
                self.written.extend_from_slice(buf);
                return Ok(buf.len());
            }
            return Err(std::io::Error::other("still failing"));
        }
        if self.written.len() + buf.len() > self.budget {
            let n = self.budget - self.written.len();
            if n > 0 {
                self.written.extend_from_slice(&buf[..n]);
                return Ok(n);
            }
            self.failed = true;
            return Err(std::io::Error::other("the disk is full (test)"));
        }
        self.written.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        if self.failed && !self.once {
            self.calls_after_error += 1;
            return Err(std::io::Error::other("still failing"));
        }
        Ok(())
    }
}

#[test]
fn a_write_error_is_returned_and_writing_stops() {
    let f = files();
    let r = conf_join(&f.spec, &f.bits).unwrap();
    let text = r.render();
    let mut failures = Vec::new();
    for once in [false, true] {
        for budget in [0usize, 1, 100, 8191, 8192, 8193, 50_000, text.len() - 1] {
            let mut w = Failing {
                budget,
                once,
                written: Vec::new(),
                calls_after_error: 0,
                failed: false,
            };
            let res = r.print_to(&mut w);
            let what = format!("budget {budget} once {once}");
            match &res {
                Err(e) if e.to_string() == "the disk is full (test)" => {}
                other => failures.push(format!("{what}: not the first error: {other:?}")),
            }
            if w.calls_after_error != 0 {
                failures.push(format!(
                    "{what}: {} write/flush call(s) after the error ({} bytes in all)",
                    w.calls_after_error,
                    w.written.len()
                ));
            }
            if !text.as_bytes().starts_with(&w.written) {
                failures.push(format!(
                    "{what}: the bytes written are not a prefix of the report"
                ));
            }
            if w.written.len() > budget {
                failures.push(format!(
                    "{what}: {} bytes written past the error",
                    w.written.len() - budget
                ));
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// A writer that never fails gets everything, flushed (`print_to` returns `Ok`).
#[test]
fn a_good_writer_gets_everything() {
    let f = files();
    let r = conf_join(&f.spec, &f.bits).unwrap();
    let mut w = Failing {
        budget: usize::MAX,
        once: false,
        written: Vec::new(),
        calls_after_error: 0,
        failed: false,
    };
    r.print_to(&mut w).unwrap();
    assert_eq!(w.written, r.render().into_bytes());
}

// -------------------------------------------------------------- conf-join --

fn conf_join_bin(args: &[&str]) -> (String, String, i32) {
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .args(args)
            .output()
            .unwrap()
    };
    (
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
        out.status.code().unwrap_or(-1),
    )
}

/// conf-join's stdout is exactly the report (render) and then the measurement block.
#[test]
fn conf_join_stdout_is_the_report_then_the_block() {
    let f = files();
    let (s, i, b) = (
        f.spec.to_str().unwrap(),
        f.imp.to_str().unwrap(),
        f.bits.to_str().unwrap(),
    );
    let cases: Vec<(Vec<&str>, JoinReport)> = vec![
        (vec![s, s], conf_join(&f.spec, &f.spec).unwrap()),
        (vec![s, i], conf_join(&f.spec, &f.imp).unwrap()),
        (
            vec!["--merge", s, b],
            conf_join_merge(&f.spec, &f.bits).unwrap(),
        ),
        (vec![s, b], conf_join(&f.spec, &f.bits).unwrap()),
    ];
    for (args, r) in cases {
        let (o, e, c) = conf_join_bin(&args);
        let (report, block) = o
            .split_once("--- measurements\n")
            .unwrap_or_else(|| panic!("{args:?}: no block\n{o}\n{e}"));
        assert_eq!(report, r.render(), "{args:?}: the report");
        assert!(
            block.lines().any(|l| l.starts_with("join_ms: ")),
            "{args:?}: {block}"
        );
        assert_eq!(o.matches("--- measurements").count(), 1, "{args:?}");
        assert_eq!(c, i32::from(r.exit_code()), "{args:?}");
    }
}

/// A writer that accepts every byte but fails on flush. `print_to` returns
/// that error, and no write or flush call follows it.
struct FailsOnFlush {
    written: Vec<u8>,
    flushes: usize,
    calls_after_error: usize,
    failed: bool,
}

impl Write for FailsOnFlush {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if self.failed {
            self.calls_after_error += 1;
        }
        self.written.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.flushes += 1;
        if self.failed {
            self.calls_after_error += 1;
        }
        self.failed = true;
        Err(std::io::Error::other("flush failed (test)"))
    }
}

#[test]
fn a_flush_error_is_returned_and_nothing_follows() {
    let f = files();
    for r in [
        conf_join(&f.spec, &f.spec).unwrap(),
        conf_join(&f.spec, &f.bits).unwrap(),
    ] {
        let mut w = FailsOnFlush {
            written: Vec::new(),
            flushes: 0,
            calls_after_error: 0,
            failed: false,
        };
        let res = r.print_to(&mut w);
        match &res {
            Err(e) if e.to_string() == "flush failed (test)" => {}
            other => panic!("not the flush error: {other:?}"),
        }
        assert_eq!(w.flushes, 1, "one flush");
        assert_eq!(w.calls_after_error, 0, "no write or flush after the error");
        assert_eq!(
            w.written,
            r.render().into_bytes(),
            "every byte was handed over before the flush"
        );
    }
}
