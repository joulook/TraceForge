//! `export --only-blocked --graphs`, tested from the doc of
//! `export_with_store` and the help text, not from the code's output: the store is built from
//! the same filtered stream as the bounded summary file, one graph per blocked line (the first
//! execution of each), completed executions never stored; `--graphs-limit N` keeps the first N.
//! Programs are `only_blocked.rs`'s (copied) plus `bk` (6 blocked lines, 4 complete).
#![allow(dead_code)]
mod wg_common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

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
        "bk" => {
            // `b` receives three times; `a` sends 1 or 10, then by nondet 2 or 20, then by
            // nondet 3. Hand-derived: 2 lines with one message (b blocked), 4 with two (b
            // blocked), 4 with three (done): 6 blocked lines, 4 complete.
            let b = named("b", || {
                for _ in 0..3 {
                    let _: u32 = traceforge::recv_msg_block();
                }
            });
            let tb = b.thread().id();
            named("a", move || {
                traceforge::send_msg(tb, if traceforge::nondet() { 10u32 } else { 1 });
                if traceforge::nondet() {
                    traceforge::send_msg(tb, if traceforge::nondet() { 20u32 } else { 2 });
                    if traceforge::nondet() {
                        traceforge::send_msg(tb, 3u32);
                    }
                }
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
        Some("mixed") | Some("undset") | Some("bk") => vec!["a".to_owned(), "b".to_owned()],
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

use serde_json::Value;

fn js(s: &str) -> Value {
    serde_json::from_str(s).unwrap_or_else(|e| panic!("{e}: {s}"))
}

/// An export with a store: (ex, store lines: identity first, then the graphs).
fn export_store(dir: &Path, tag: &str, flags: &[&str], variant: &str) -> (Ex, Option<Vec<String>>) {
    let out = dir.join(format!("{tag}.jsonl"));
    let store = dir.join(format!("{tag}.graphs.jsonl"));
    let mut f = flags.to_vec();
    let s = store.to_str().unwrap().to_owned();
    f.push("--graphs");
    f.push(&s);
    let ex = export_to(&out, "spec", &f, variant);
    let st = std::fs::read_to_string(&store)
        .ok()
        .map(|t| t.lines().map(str::to_owned).collect());
    (ex, st)
}

/// Whether a stored graph has a blocked thread: a `BLK` event.
fn has_blk(g: &Value) -> bool {
    g["threads"].as_array().unwrap().iter().any(|t| {
        t["events"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["e"] == "BLK")
    })
}

fn line_blocked(l: &str) -> bool {
    let st = js(l);
    st["statuses"]
        .as_object()
        .unwrap()
        .values()
        .any(|v| v != "done")
}

/// The doc's contract on one program; returns (bounded export, its store, full store).
fn check_store(variant: &str, want_lines: usize) -> (Ex, Vec<String>, Vec<String>) {
    let d = scratch();
    let (ob, store) = export_store(&d, "ob", &["--only-blocked"], variant);
    let plain_ob = export_to(
        &d.join("plain-ob.jsonl"),
        "spec",
        &["--only-blocked"],
        variant,
    );
    let (full, fstore) = export_store(&d, "full", &[], variant);
    assert_eq!(
        (ob.code, plain_ob.code, full.code),
        (0, 0, 0),
        "{}\n{}",
        ob.text,
        full.text
    );
    let store = store.expect("a store");
    let fstore = fstore.expect("the full store");
    // The summary file is byte-identical to `--only-blocked` without `--graphs`.
    assert_eq!(
        ob.raw, plain_ob.raw,
        "{variant}: --graphs changed the summary file"
    );
    assert_eq!(
        ob.lines.len(),
        want_lines,
        "{variant}: hand-derived blocked lines"
    );
    // One graph per line of the bounded file, the identity line first.
    assert_eq!(store.len(), 1 + ob.lines.len(), "{variant}: graphs = lines");
    let id = js(&store[0]);
    assert!(
        id["run"]["iteration"].is_null(),
        "{variant}: identity line first"
    );
    assert_eq!(
        id["export"],
        js(&ob.header),
        "{variant}: identity names the bounded header"
    );
    let mut lines_seen = Vec::new();
    for raw in &store[1..] {
        let g = js(raw);
        assert_eq!(
            g["export"],
            js(&ob.header),
            "{variant}: each graph names the bounded header"
        );
        let line = g["line"].as_str().unwrap().to_owned();
        assert!(
            ob.lines.contains(&line),
            "{variant}: a stored line not in the file: {line}"
        );
        // Every stored graph is a blocked execution; no completed execution is stored.
        assert!(
            has_blk(&g),
            "{variant}: a stored graph without a blocked thread: {line}"
        );
        lines_seen.push(line);
    }
    let mut sorted = lines_seen.clone();
    sorted.sort();
    assert_eq!(sorted, ob.lines, "{variant}: each line exactly once");
    // The full export's store pairs each line with its first execution. A line that shows a
    // blocked visible thread can only come from blocked executions, so both stores hold the same
    // graph for it (only the header's `enumeration` differs).
    for raw in &store[1..] {
        let g = js(raw);
        let line = g["line"].as_str().unwrap();
        let fg = fstore[1..]
            .iter()
            .map(|r| js(r))
            .find(|f| f["line"] == line)
            .expect("the full store has the line");
        if line_blocked(line) {
            let (mut a, mut b) = (g.clone(), fg.clone());
            a["export"] = Value::Null;
            b["export"] = Value::Null;
            assert_eq!(
                a, b,
                "{variant}: the pairing differs from the full store's for {line}"
            );
        }
    }
    // The full store: one graph per full line, complete headers (unchanged contract).
    assert_eq!(fstore.len(), 1 + full.lines.len(), "{variant}: full store");
    for raw in &fstore[1..] {
        assert_eq!(js(raw)["export"]["enumeration"], "complete");
    }
    (ob, store, fstore)
}

#[test]
fn one_blocked_graph_per_bounded_line() {
    check_store("mixed", 2);
    check_store("bk", 6);
    check_store("all", 1);
}

/// `shared`: the line is the same for the blocked and the completed execution (the blocked
/// thread is invisible). The bounded store must hold a blocked execution for it, whatever the
/// full store pairs with the line.
#[test]
fn shared_line_gets_a_blocked_witness() {
    let (_, store, fstore) = check_store("shared", 1);
    let g = js(&store[1]);
    let fg = js(&fstore[1]);
    println!(
        "shared: bounded iteration {}, full iteration {}, full has BLK {}",
        g["run"]["iteration"],
        fg["run"]["iteration"],
        has_blk(&fg)
    );
    assert!(has_blk(&g));
}

#[test]
fn limit_keeps_the_first_blocked_lines() {
    let d = scratch();
    let (_, all) = export_store(&d, "all", &["--only-blocked"], "bk");
    let all = all.unwrap();
    assert_eq!(all.len(), 7);
    for n in [0usize, 1, 3, 6, 100] {
        let lim = n.to_string();
        let (ex, st) = export_store(
            &d,
            &format!("l{n}"),
            &["--only-blocked", "--graphs-limit", &lim],
            "bk",
        );
        assert_eq!(ex.code, 0, "{}", ex.text);
        let st = st.unwrap();
        let want = 1 + n.min(6);
        assert_eq!(st.len(), want, "limit {n}");
        assert_eq!(st[..], all[..want], "limit {n}: the first graphs");
        assert_eq!(ex.lines.len(), 6, "limit {n}: the file keeps every line");
    }
}

/// Zero blocked executions: a header-only file and a store with the identity line only, as the
/// full export's store with `--graphs-limit 0` (its empty case), up to the header.
#[test]
fn zero_blocked_executions() {
    let d = scratch();
    let (ob, st) = export_store(&d, "ob", &["--only-blocked"], "none");
    assert_eq!(ob.code, 0, "{}", ob.text);
    assert!(ob.lines.is_empty());
    let st = st.expect("a store file");
    let (full0, fst) = export_store(&d, "f0", &["--graphs-limit", "0"], "none");
    assert_eq!(full0.code, 0);
    let fst = fst.unwrap();
    assert_eq!(st.len(), 1, "identity only: {st:?}");
    assert_eq!(fst.len(), 1);
    let (mut a, mut b) = (js(&st[0]), js(&fst[0]));
    assert_eq!(a["export"], js(&ob.header));
    a["export"] = Value::Null;
    b["export"] = Value::Null;
    assert_eq!(a, b, "the identity lines differ beyond the header");
}

/// Every stored graph replays (the existing `replay` tool), and as the line it is stored with.
#[test]
fn stored_blocked_graphs_replay() {
    let d = scratch();
    let (_, st) = export_store(&d, "ob", &["--only-blocked"], "bk");
    let st = st.unwrap();
    for (i, raw) in st[1..].iter().enumerate() {
        let g = d.join(format!("g{i}.json"));
        std::fs::write(&g, format!("{raw}\n")).unwrap();
        let (t, c) = cli(&[
            "replay",
            "--graph",
            g.to_str().unwrap(),
            "--allow-source-change",
            "--allow-tool-change",
        ]);
        assert_eq!(c, 0, "graph {i}: {t}");
        assert!(t.contains("replay: reproduced"), "graph {i}: {t}");
    }
}

#[test]
fn refusals_unchanged() {
    let d = scratch();
    let out = d.join("r.jsonl");
    let o = out.to_str().unwrap();
    let g = d.join("g.jsonl");
    let gp = g.to_str().unwrap();
    let spec = d.join("spec.jsonl");
    assert_eq!(export_to(&spec, "spec", &[], "mixed").code, 0);
    let s = spec.to_str().unwrap();
    let ob = "--only-blocked requires export and --threads 1";
    let stream = "--stream requires export and no --graphs";
    let cases: Vec<(Vec<&str>, &str)> = vec![
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--only-blocked",
                "--threads",
                "2",
                "--",
                "mixed",
            ],
            ob,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--only-blocked",
                "--threads",
                "2",
                "--graphs",
                gp,
                "--",
                "mixed",
            ],
            ob,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--only-blocked",
                "--stream",
                "--graphs",
                gp,
                "--",
                "mixed",
            ],
            stream,
        ),
        (vec!["count", "spec", "--only-blocked", "--", "mixed"], ob),
        (
            vec!["online", "--spec", s, "--only-blocked", "--", "mixed"],
            ob,
        ),
        (
            vec![
                "online",
                "--spec",
                s,
                "--only-blocked",
                "--graphs",
                gp,
                "--",
                "mixed",
            ],
            ob,
        ),
    ];
    for (a, msg) in cases {
        let (t, c) = cli(&a);
        assert_eq!(c, 2, "{a:?}: {t}");
        assert!(t.contains(msg), "{a:?}: {t}");
    }
    assert!(!out.exists() && !g.exists());
    // `--only-blocked --stream` without `--graphs` still works.
    let (t, c) = cli(&[
        "export",
        "spec",
        "--out",
        o,
        "--only-blocked",
        "--stream",
        "--",
        "mixed",
    ]);
    assert_eq!(c, 0, "{t}");
}

/// `shared` over several seeds (the seed decides which execution comes first): the bounded store
/// always holds a blocked graph for the line; the full store holds whichever came first.
#[test]
fn shared_line_blocked_witness_over_seeds() {
    let mut full_completed_first = 0;
    for seed in 0..6 {
        let d = scratch();
        let sd = seed.to_string();
        let (ob, st) = export_store(&d, "ob", &["--only-blocked", "--seed", &sd], "shared");
        let (full, fst) = export_store(&d, "full", &["--seed", &sd], "shared");
        assert_eq!((ob.code, full.code), (0, 0));
        let (st, fst) = (st.unwrap(), fst.unwrap());
        assert_eq!(st.len(), 2, "seed {seed}");
        assert!(
            has_blk(&js(&st[1])),
            "seed {seed}: the bounded store's graph is not blocked"
        );
        if !has_blk(&js(&fst[1])) {
            full_completed_first += 1;
        }
    }
    println!(
        "shared: the full store paired a completed execution at {full_completed_first} of 6 seeds"
    );
}

// ------------------------------------------- the bounded store as implementation input --

/// Item 10's accepted reader path: the `--only-blocked --graphs` file and store as the
/// *implementation* of `conf-join --witness-dir` (a bounded implementation is accepted; only a
/// bounded specification is refused). Spec: `mixed`, full export with its store. Impl: `bk`,
/// bounded, with its store. Hand-derived: of `bk`'s 6 blocked lines, the two one-message lines
/// are `mixed`'s blocked lines (covered); the four two-message lines (b blocked after 1/10 then
/// 2/20) are not in `mixed` (whose two-message lines end with b done): 4 uncovered, a violation.
/// Each witness graph is the bounded store's graph of its line, with `join` filled.
#[test]
fn bounded_store_as_the_join_implementation() {
    let d = scratch();
    let (spec, sstore) = export_store(&d, "spec", &[], "mixed");
    let imp_out = d.join("impl.jsonl");
    let imp_store = d.join("impl.graphs.jsonl");
    let imp = export_to(
        &imp_out,
        "impl",
        &["--only-blocked", "--graphs", imp_store.to_str().unwrap()],
        "bk",
    );
    assert_eq!((spec.code, imp.code), (0, 0), "{}", imp.text);
    let sstore_path = d.join("spec.graphs.jsonl");
    assert!(sstore.is_some());
    let uncovered: Vec<String> = imp
        .lines
        .iter()
        .filter(|l| !spec.lines.contains(l))
        .cloned()
        .collect();
    assert_eq!(uncovered.len(), 4, "hand-derived: {uncovered:?}");
    let w = d.join("w");
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .args([
                "--witness-dir",
                w.to_str().unwrap(),
                "--spec-graphs",
                sstore_path.to_str().unwrap(),
                "--impl-graphs",
                imp_store.to_str().unwrap(),
                d.join("spec.jsonl").to_str().unwrap(),
                imp_out.to_str().unwrap(),
            ])
            .output()
            .unwrap()
    };
    let (o, e) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    println!("conf-join: {:?}\n{o}---\n{e}---", out.status);
    assert_eq!(out.status.code(), Some(1), "a violation");
    let store: Vec<Value> = std::fs::read_to_string(&imp_store)
        .unwrap()
        .lines()
        .skip(1)
        .map(js)
        .collect();
    let mut seen = Vec::new();
    for n in 1..=uncovered.len() {
        let p = w.join(format!("{n}.graph.json"));
        let g = js(std::fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("{}: {e}", p.display()))
            .trim_end());
        let line = g["line"].as_str().unwrap().to_owned();
        assert!(
            uncovered.contains(&line),
            "graph {n} is not of an uncovered line: {line}"
        );
        assert!(has_blk(&g), "graph {n} is not blocked");
        assert!(!g["join"].is_null(), "graph {n}: join not filled");
        let base = store
            .iter()
            .find(|s| s["line"] == line.as_str())
            .expect("the store holds the line");
        let mut a = g.clone();
        a["join"] = Value::Null;
        a["nearest"] = Value::Null;
        assert_eq!(&a, base, "graph {n}: not the bounded store's graph");
        assert_eq!(g["export"]["enumeration"], "bounded");
        seen.push(line);
    }
    seen.sort();
    let mut u = uncovered.clone();
    u.sort();
    assert_eq!(seen, u, "one witness per uncovered line");
    let index = std::fs::read_to_string(w.join("index.tsv")).unwrap();
    assert_eq!(index.lines().count(), 1 + 4, "{index}");
    assert!(
        index.lines().skip(1).all(|r| r.contains("\tok\t")),
        "{index}"
    );
}
