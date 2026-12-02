//! `export --only-blocked` (feat/e5-valuehash), tested from its contract, not from the code's
//! output. Every expectation is derived from a full export of the same program and arguments
//! (the reference) or written by hand from the program text.
//!
//! Programs (ARGS[0] selects one; the spec and the implementation are the same body):
//! - `mixed`: visible `a`, `b`. `a` sends `1` or `10` (nondet) to `b`, then, by nondet, a
//!   second message `2`; `b` receives twice. Hand-derived: 4 executions, 2 blocked (`b` waits on
//!   its second receive), 2 complete, 4 distinct lines (2 per class).
//! - `shared`: visible `v` sends `1` to itself and receives it; invisible `h` blocks on a receive
//!   nobody answers, by nondet. Hand-derived: 2 executions, 1 blocked, 1 complete, both with the
//!   same visible line.
//! - `none`: `v` sends to itself and receives. 1 complete, 0 blocked.
//! - `all`: `b` receives, nobody sends. 1 blocked, 0 complete.
//! - `undset`: `mixed`'s shape, but the complete executions send an undeclared empty set
//!   (`{}`), which a full export refuses.
mod wg_common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use traceforge::conformance::{conf_join, conf_join_decide};
use traceforge::program::{run_cli, Program};
use wg_common::*;

/// Never declared: its empty value prints `{}`.
#[derive(Clone, Debug, PartialEq)]
struct Und(BTreeSet<u32>);

fn body(variant: &str) {
    match variant {
        "mixed" | "undset" => {
            let und = variant == "undset";
            let b = named("b", move || {
                let _: u32 = traceforge::recv_msg_block();
                if und {
                    let _: Und = traceforge::recv_msg_block();
                } else {
                    let _: u32 = traceforge::recv_msg_block();
                }
            });
            let tb = b.thread().id();
            named("a", move || {
                let first: u32 = if traceforge::nondet() { 10 } else { 1 };
                traceforge::send_msg(tb, first);
                if traceforge::nondet() {
                    if und {
                        traceforge::send_msg(tb, Und(BTreeSet::new()));
                    } else {
                        traceforge::send_msg(tb, 2u32);
                    }
                }
            });
        }
        "shared" => {
            named("h", || {
                if traceforge::nondet() {
                    let _: u32 = traceforge::recv_msg_block();
                }
            });
            named("v", || {
                traceforge::send_msg(me(), 1u32);
                let _: u32 = traceforge::recv_msg_block();
            });
        }
        "none" => {
            named("v", || {
                traceforge::send_msg(me(), 1u32);
                let _: u32 = traceforge::recv_msg_block();
            });
        }
        "all" => {
            named("b", || {
                let _: u32 = traceforge::recv_msg_block();
            });
        }
        other => panic!("unknown variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    match a.first().map(String::as_str) {
        Some("mixed") | Some("undset") => vec!["a".to_owned(), "b".to_owned()],
        Some("all") => vec!["b".to_owned()],
        _ => vec!["v".to_owned()],
    }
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

fn strs(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

fn cli(args: &[&str]) -> (String, u8) {
    let (t, c) = run_cli(&program(), &strs(args));
    println!("run_cli {args:?}: exit {c}\n{t}---");
    (t, c)
}

/// One export: the CLI text, exit code, the file's header and its lines (file order).
struct Ex {
    text: String,
    code: u8,
    header: String,
    lines: Vec<String>,
    raw: String,
}

fn export_to(out: &Path, side: &str, flags: &[&str], variant: &str) -> Ex {
    let mut a = vec!["export", side, "--out", out.to_str().unwrap()];
    a.extend_from_slice(flags);
    a.extend_from_slice(&["--", variant]);
    let (text, code) = cli(&a);
    let raw = std::fs::read_to_string(out).unwrap_or_default();
    println!("--- file {}\n{raw}---", out.display());
    let mut it = raw.lines();
    let header = it.next().unwrap_or_default().to_owned();
    let lines = it.map(str::to_owned).collect();
    Ex {
        text,
        code,
        header,
        lines,
        raw,
    }
}

fn pair(side: &str, variant: &str) -> (Ex, Ex, PathBuf, PathBuf) {
    let d = scratch();
    let (fp, bp) = (d.join("full.jsonl"), d.join("blocked.jsonl"));
    let full = export_to(&fp, side, &[], variant);
    let only = export_to(&bp, side, &["--only-blocked"], variant);
    (full, only, fp, bp)
}

/// `key: N` from the measurement block.
fn meas(text: &str, key: &str) -> u64 {
    let block = text
        .split("--- measurements\n")
        .nth(1)
        .unwrap_or_else(|| panic!("no block: {text}"));
    let pre = format!("{key}: ");
    let v = block
        .lines()
        .find_map(|l| l.strip_prefix(pre.as_str()))
        .unwrap_or_else(|| panic!("no `{key}` in the block: {block}"));
    v.trim()
        .parse()
        .unwrap_or_else(|_| panic!("`{key}: {v}` is not a number"))
}

/// The header of a full export, by hand from the format: `enumeration` `e`.
fn header_of(program: &str, size: &str, vis: &[&str], model: &str, e: &str) -> String {
    let v: Vec<String> = vis.iter().map(|n| format!("\"{n}\"")).collect();
    format!(
        "{{\"format\":1,\"minor\":1,\"tool\":\"traceforge\",\"program\":\"{program}\",\"size\":\"{size}\",\
         \"visible\":[{}],\"roles\":[{}],\"model\":\"{model}\",\"enumeration\":\"{e}\",\"encoding\":1}}",
        v.join(","),
        v.join(",")
    )
}

/// A line is a blocked execution's when some visible status is not `done`.
fn is_blocked_line(l: &str) -> bool {
    let st = l
        .split("\"statuses\":{")
        .nth(1)
        .unwrap()
        .split('}')
        .next()
        .unwrap();
    st.split(',').any(|kv| !kv.ends_with(":\"done\""))
}

/// Items 1-3 on one program: lines, counters, header.
fn check_contract(variant: &str, side: &str, exp_blocked: u64, exp_complete: u64) -> (Ex, Ex) {
    let (full, only, _, _) = pair(side, variant);
    assert_eq!(full.code, 0, "full: {}", full.text);
    assert_eq!(only.code, 0, "only: {}", only.text);
    // Hand-derived counters.
    assert_eq!(
        meas(&full.text, "graphs_blocked"),
        exp_blocked,
        "full blocked"
    );
    assert_eq!(
        meas(&full.text, "graphs_complete"),
        exp_complete,
        "full complete"
    );
    // Item 2.
    assert_eq!(
        meas(&only.text, "graphs_blocked"),
        meas(&full.text, "graphs_blocked")
    );
    assert_eq!(
        meas(&only.text, "graphs_complete"),
        meas(&full.text, "graphs_complete")
    );
    // Item 3: the header, field by field equal but `enumeration`.
    assert!(
        full.header.contains("\"enumeration\":\"complete\""),
        "{}",
        full.header
    );
    assert_eq!(
        only.header,
        full.header.replacen(
            "\"enumeration\":\"complete\"",
            "\"enumeration\":\"bounded\"",
            1
        )
    );
    // Item 1: lines are a subset of the full export's, in the same (byte) order, no repeats.
    let mut sorted = only.lines.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(sorted, only.lines, "only-blocked lines sorted and distinct");
    for l in &only.lines {
        assert!(full.lines.contains(l), "line not in the full export: {l}");
    }
    (full, only)
}

// ---------------------------------------------------------------- item 1-3 --

#[test]
fn mixed_keeps_exactly_the_blocked_lines() {
    for side in ["spec", "impl"] {
        let (full, only) = check_contract("mixed", side, 2, 2);
        // Hand-derived lines.
        assert_eq!(full.lines.len(), 4, "4 distinct lines");
        let want: Vec<String> = full
            .lines
            .iter()
            .filter(|l| is_blocked_line(l))
            .cloned()
            .collect();
        assert_eq!(want.len(), 2, "two blocked lines in the full export");
        assert_eq!(only.lines, want);
        // The blocked lines are the ones where `b` received one value: 1 or 10.
        for (l, v) in only.lines.iter().zip(["10", "1"]) {
            // byte order: `0` < `}`
            assert!(
                l.contains("\"b\":\"blocked\"") || !l.contains("\"b\":\"done\""),
                "{l}"
            );
            assert!(
                l.contains(&format!("\"a\":[{{\"s\":{v}}}]")),
                "{l} sends {v}"
            );
        }
    }
}

#[test]
fn line_shared_by_blocked_and_complete_appears_in_both() {
    let (full, only) = check_contract("shared", "spec", 1, 1);
    assert_eq!(
        full.lines.len(),
        1,
        "the invisible thread does not split the line"
    );
    assert_eq!(only.lines, full.lines);
}

#[test]
fn no_blocked_execution_gives_a_header_only_file() {
    let (full, only) = check_contract("none", "spec", 0, 1);
    assert_eq!(full.lines.len(), 1);
    assert!(only.lines.is_empty(), "{:?}", only.lines);
    assert_eq!(
        only.raw,
        format!("{}\n", only.header),
        "header line only, newline-terminated"
    );
}

#[test]
fn all_blocked_gives_the_full_lines() {
    let (full, only) = check_contract("all", "spec", 1, 0);
    assert_eq!(only.lines, full.lines);
    assert_eq!(only.lines.len(), 1);
}

#[test]
fn header_fields_with_program_size_model() {
    let d = scratch();
    let base = ["--program", "P", "--size", "S", "--model", "bag"];
    let full = export_to(&d.join("f.jsonl"), "spec", &base, "mixed");
    let mut fl = base.to_vec();
    fl.push("--only-blocked");
    let only = export_to(&d.join("b.jsonl"), "spec", &fl, "mixed");
    assert_eq!(
        (full.code, only.code),
        (0, 0),
        "{}\n{}",
        full.text,
        only.text
    );
    assert_eq!(
        full.header,
        header_of("P", "S", &["a", "b"], "asyn", "complete")
    );
    assert_eq!(
        only.header,
        header_of("P", "S", &["a", "b"], "asyn", "bounded")
    );
    // The flag after the other options and before them give the same file.
    let mut fl2 = vec!["--only-blocked"];
    fl2.extend_from_slice(&base);
    let only2 = export_to(&d.join("b2.jsonl"), "spec", &fl2, "mixed");
    assert_eq!(only2.raw, only.raw);
    // `--threads 1` explicitly is allowed.
    let mut fl3 = fl.clone();
    fl3.extend_from_slice(&["--threads", "1"]);
    let only3 = export_to(&d.join("b3.jsonl"), "spec", &fl3, "mixed");
    assert_eq!(only3.code, 0, "{}", only3.text);
    assert_eq!(only3.raw, only.raw);
}

// ------------------------------------------------------------------ item 4 --

#[test]
fn without_the_flag_nothing_changes() {
    let d = scratch();
    let a = export_to(&d.join("a.jsonl"), "spec", &[], "mixed");
    assert_eq!(a.code, 0, "{}", a.text);
    // The format with `enumeration` complete; program and size are the defaults, read back.
    let field = |k: &str| {
        let pre = format!("\"{k}\":\"");
        a.header
            .split(pre.as_str())
            .nth(1)
            .unwrap()
            .split('"')
            .next()
            .unwrap()
            .to_owned()
    };
    let (pg, sz) = (field("program"), field("size"));
    assert_eq!(
        a.header,
        header_of(&pg, &sz, &["a", "b"], "p2p", "complete")
    );
    let b = export_to(&d.join("b.jsonl"), "spec", &[], "mixed");
    assert_eq!(a.raw, b.raw, "deterministic");
    // Every line of the full export, sorted bytewise, distinct.
    let mut s = a.lines.clone();
    s.sort();
    s.dedup();
    assert_eq!(s, a.lines);
}

#[test]
fn flag_after_double_dash_is_a_program_argument() {
    // ARGS = ["none", "--only-blocked"]: the variant is still `none`, the header complete.
    let d = scratch();
    let out = d.join("x.jsonl");
    let (t, c) = cli(&[
        "export",
        "spec",
        "--out",
        out.to_str().unwrap(),
        "--",
        "none",
        "--only-blocked",
    ]);
    assert_eq!(c, 0, "{t}");
    let raw = std::fs::read_to_string(&out).unwrap();
    assert!(
        raw.lines()
            .next()
            .unwrap()
            .contains("\"enumeration\":\"complete\""),
        "{raw}"
    );
    assert_eq!(raw.lines().count(), 2, "{raw}");
}

// ------------------------------------------------------------------ item 5 --

const REFUSAL: &str = "--only-blocked requires export and --threads 1";

fn refused(args: &[&str]) {
    let (t, c) = cli(args);
    assert_eq!(c, 2, "{args:?}: {t}");
    assert!(t.contains(REFUSAL), "{args:?}: {t}");
}

#[test]
fn refusals() {
    let d = scratch();
    let out = d.join("r.jsonl");
    let o = out.to_str().unwrap();
    let g = d.join("graphs");
    let gp = g.to_str().unwrap();
    let spec = d.join("spec.jsonl");
    let s = spec.to_str().unwrap();
    // A valid spec file for `online --spec`, so a refusal is not about the spec.
    let ok = export_to(&spec, "spec", &[], "mixed");
    assert_eq!(ok.code, 0);
    refused(&["count", "spec", "--only-blocked", "--", "mixed"]);
    refused(&["count", "impl", "--only-blocked", "--", "mixed"]);
    refused(&["conf", "--only-blocked", "--", "mixed"]);
    refused(&["online", "--spec", s, "--only-blocked", "--", "mixed"]);
    refused(&[
        "export",
        "spec",
        "--out",
        o,
        "--threads",
        "2",
        "--only-blocked",
        "--",
        "mixed",
    ]);
    refused(&[
        "export",
        "spec",
        "--only-blocked",
        "--threads",
        "2",
        "--out",
        o,
        "--",
        "mixed",
    ]);
    refused(&[
        "export",
        "impl",
        "--out",
        o,
        "--only-blocked",
        "--graphs",
        gp,
        "--threads",
        "2",
        "--",
        "mixed",
    ]);
    refused(&[
        "export",
        "spec",
        "--out",
        o,
        "--graphs",
        gp,
        "--threads",
        "4",
        "--only-blocked",
        "--",
        "mixed",
    ]);
    assert!(!out.exists(), "a refused export writes no file");
    assert!(!g.exists(), "a refused export writes no store");
    // `--only-blocked --graphs` is accepted now (see `only_blocked_graphs.rs`);
    // with `--threads N > 1` it is refused, above, by `--only-blocked`'s own rule.
}

// ------------------------------------------------------------------ item 6 --

#[test]
fn join_refuses_a_bounded_specification() {
    let (full, only, fp, bp) = pair("spec", "mixed");
    assert_eq!((full.code, only.code), (0, 0));
    let d = scratch();
    let ip = d.join("impl.jsonl");
    let imp = export_to(&ip, "impl", &[], "mixed");
    assert_eq!(imp.code, 0);
    // Control: the full spec joins.
    assert!(
        conf_join(&fp, &ip).is_ok(),
        "control: {:?}",
        conf_join(&fp, &ip).err()
    );
    let e = conf_join(&bp, &ip).expect_err("a bounded specification must be refused");
    println!("conf_join: {e:?}");
    assert!(format!("{e:?}").contains("bounded"), "{e:?}");
    let e = conf_join_decide(&bp, &ip, 1000).expect_err("decide must refuse too");
    assert!(format!("{e:?}").contains("bounded"), "{e:?}");
    // The CLI binary: exit 2, the pairing check's C4.
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .args([bp.to_str().unwrap(), ip.to_str().unwrap()])
            .output()
            .unwrap()
    };
    let (so, se) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    println!("conf-join: {:?}\n{so}---\n{se}---", out.status);
    assert_eq!(out.status.code(), Some(2));
    assert!(format!("{so}{se}").contains("bounded"), "{so}{se}");
}

// ---------------------------------------------- refusals of complete-only values --

/// The payload checks and the encoding apply to the blocked executions only, so a run whose
/// full export is refused for a value only a completed execution holds is not refused here.
/// `undset`: the complete executions send an undeclared `{}` (the full export refuses it); the
/// blocked ones (no second send) are `mixed`'s, so their lines are derived by hand: `b` receives
/// `10` or `1` and waits on its second receive. Byte order puts `10` first (`0` < `}`).
#[test]
fn complete_only_value_refusal_does_not_refuse_only_blocked() {
    let (full, only, _, _) = pair("spec", "undset");
    assert_eq!(full.code, 2, "{}", full.text);
    let refusal =
        "program: export refused: a value of type `only_blocked::Und` holds an empty `{}` \
        whose type is not declared a set";
    assert!(full.text.starts_with(refusal), "{}", full.text);
    assert_eq!(only.code, 0, "{}", only.text);
    let line = |v: &str| {
        format!(
            "{{\"statuses\":{{\"a\":\"done\",\"b\":\"blocked\"}},\"words\":{{\"a\":[{{\"s\":{v}}}],\
             \"b\":[{{\"r\":{v}}}]}},\"counts\":[0,1]}}"
        )
    };
    assert_eq!(only.lines, vec![line("10"), line("1")]);
    assert!(
        only.header.contains("\"enumeration\":\"bounded\""),
        "{}",
        only.header
    );
    // Hand-derived counters: 4 executions, 2 blocked, 2 complete.
    assert_eq!(meas(&only.text, "graphs_blocked"), 2, "{}", only.text);
    assert_eq!(meas(&only.text, "graphs_complete"), 2, "{}", only.text);
}
