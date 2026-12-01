//! `export --stream --threads N`, tested from its contract, not from
//! the code's output. References: the in-memory partitioned export (`export --threads N`, same
//! ARGS) always, and the sequential export (`export`, same ARGS) when the program holds no
//! `ThreadId` values. Programs are `stream_export.rs`'s (copied: an integration test file cannot
//! share them without a module), plus `many13`: `v` sends itself 13 nondet bits, 8192 lines,
//! more than the default `flush_entries` (4096) in total, so a worker may flush mid-run.
//!
//! Hand-derived line counts: `mixed` 4, `tids` 2, `mixtids` 2, `invis` 2, `sets` 2, `many`
//! 1024, `many13` 8192, `alike` 1 (partitioned: same-shape alike-rendering not refused),
//! `late-a`/`late-b` 2 (partitioned: per-graph thread names, no conflict).
mod wg_common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use traceforge::program::{run_cli, Program};
use wg_common::*;

#[derive(Clone, Debug, PartialEq)]
struct Und(BTreeSet<u32>);

#[derive(Clone)]
struct W(u32);
impl PartialEq for W {
    fn eq(&self, o: &Self) -> bool {
        self.0 == o.0
    }
}
impl std::fmt::Debug for W {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "W(0)")
    }
}

/// `Debug` panics: the export's encoding of the line panics in a worker (a panic unwinding
/// through the run, not a program error).
#[derive(Clone, PartialEq)]
struct Boom(u32);
impl std::fmt::Debug for Boom {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        panic!("Boom's Debug (test)")
    }
}

fn self_send<T: traceforge::msg::Message + 'static>(m: T) {
    traceforge::send_msg(me(), m);
    let _: T = traceforge::recv_msg_block();
}

fn late(send_when_x_first: bool) {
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
        if x_first == send_when_x_first {
            self_send(tx);
        } else {
            self_send(0u32);
        }
    });
}

fn body(variant: &str) {
    match variant {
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
        "tids" | "mixtids" => {
            let mix = variant == "mixtids";
            let x = named("x", || {});
            let y = named("y", || {});
            let (tx, ty) = (x.thread().id(), y.thread().id());
            named("v", move || {
                if traceforge::nondet() {
                    self_send(tx);
                } else if mix {
                    self_send(7u32);
                } else {
                    self_send(ty);
                }
            });
        }
        "invis" => {
            let v = named("v", || {
                let _: u32 = traceforge::recv_msg_block();
            });
            let tv = v.thread().id();
            named("h", move || {
                let n: u32 = if traceforge::nondet() { 2 } else { 1 };
                traceforge::send_msg(tv, n);
            });
        }
        "sets" => {
            named("v", || {
                let s = if traceforge::nondet() {
                    BTreeSet::from([1u32, 2])
                } else {
                    BTreeSet::from([3u32])
                };
                self_send(s);
            });
        }
        "many" | "many13" => {
            let k = if variant == "many" { 10 } else { 13 };
            named("v", move || {
                for _ in 0..k {
                    let b = traceforge::nondet() as u32;
                    traceforge::send_msg(me(), b);
                }
            });
        }
        "late-a" => late(true),
        "late-b" => late(false),
        "undset" => {
            named("v", || self_send(Und(BTreeSet::new())));
        }
        "map" => {
            named("v", || self_send(BTreeMap::from([(1u32, 2u32)])));
        }
        "payload" => {
            let h = named("h", || {});
            let th = h.thread().id();
            named("v", move || self_send(th));
        }
        "i32u32" => {
            named("v", || {
                if traceforge::nondet() {
                    self_send(1i32);
                } else {
                    self_send(1u32);
                }
            });
        }
        "alike" => {
            named("v", || {
                let w = if traceforge::nondet() { W(1) } else { W(2) };
                self_send(w);
            });
        }
        "boom" => {
            named("v", || {
                for _ in 0..4 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
                traceforge::send_msg(me(), Boom(1));
            });
        }
        "none" => {
            named("v", || self_send(1u32));
        }
        other => panic!("unknown variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("mixed") => &["a", "b"],
        Some("tids") | Some("mixtids") | Some("late-a") | Some("late-b") => &["v", "x", "y"],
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

fn cli(args: &[&str]) -> (String, u8) {
    let a: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let (t, c) = run_cli(&program(), &a);
    println!("run_cli {args:?}: exit {c}\n{t}---");
    (t, c)
}

struct Ex {
    text: String,
    code: u8,
    raw: Option<Vec<u8>>,
}

impl Ex {
    fn lines(&self) -> Vec<String> {
        let raw = self.raw.as_ref().expect("a file");
        String::from_utf8(raw.clone())
            .unwrap()
            .lines()
            .skip(1)
            .map(str::to_owned)
            .collect()
    }
}

fn export_to(out: &Path, side: &str, flags: &[&str], variant: &str) -> Ex {
    let mut a = vec!["export", side, "--out", out.to_str().unwrap()];
    a.extend_from_slice(flags);
    a.extend_from_slice(&["--", variant]);
    let (text, code) = cli(&a);
    let raw = std::fs::read(out).ok();
    if let Some(r) = &raw {
        println!(
            "--- file {}\n{}---",
            out.display(),
            String::from_utf8_lossy(r)
        );
    }
    Ex { text, code, raw }
}

fn with_suffix(p: &Path, s: &str) -> PathBuf {
    let mut o = p.as_os_str().to_owned();
    o.push(s);
    PathBuf::from(o)
}

/// Neither `<out>.tmp` nor `<out>.chunks` is left.
fn no_leftovers(out: &Path) {
    let tmp = with_suffix(out, ".tmp");
    let chunks = with_suffix(out, ".chunks");
    assert!(!tmp.exists(), "{} left behind", tmp.display());
    assert!(!chunks.exists(), "{} left behind", chunks.display());
}

/// The in-memory export and the `--stream` export with `flags`: (memory, stream, stream out).
fn pair(side: &str, flags: &[&str], variant: &str) -> (Ex, Ex, PathBuf) {
    let d = scratch();
    let (mp, sp) = (d.join("mem.jsonl"), d.join("stream.jsonl"));
    let mem = export_to(&mp, side, flags, variant);
    let mut f = flags.to_vec();
    f.push("--stream");
    let st = export_to(&sp, side, &f, variant);
    // Cleanup is item 2's, asserted in the `failure_cleanup_*` tests and on success here.
    assert!(
        !with_suffix(&sp, ".tmp").exists(),
        "{variant}: .tmp left behind"
    );
    if st.code == 0 {
        no_leftovers(&sp);
    }
    (mem, st, sp)
}

fn meas(text: &str, key: &str) -> String {
    let block = text
        .split("--- measurements\n")
        .nth(1)
        .unwrap_or_else(|| panic!("no block: {text}"));
    let pre = format!("{key}: ");
    block
        .lines()
        .find_map(|l| l.strip_prefix(pre.as_str()))
        .unwrap_or_else(|| panic!("no `{key}`: {block}"))
        .to_owned()
}

/// `exported: N lines` from the first line of the CLI text.
fn exported_lines(text: &str) -> String {
    let l = text.lines().next().unwrap();
    assert!(l.starts_with("exported: "), "{text}");
    l.split(" lines").next().unwrap().to_owned()
}

const NS: [&str; 3] = ["2", "4", "8"];

fn threads(n: &str, extra: &[&str]) -> Vec<String> {
    let mut v = vec!["--threads".to_owned(), n.to_owned()];
    v.extend(extra.iter().map(|s| s.to_string()));
    v
}

fn as_strs(v: &[String]) -> Vec<&str> {
    v.iter().map(String::as_str).collect()
}

/// Items 1, 2: `--stream --threads n` against `--threads n`, and against the sequential export
/// when `seq`; returns nothing, asserts the file bytes, the line count and the counters.
fn identical_p(side: &str, variant: &str, want_lines: usize, seq: bool, extra: &[&str]) {
    let d = scratch();
    let sq = export_to(&d.join("seq.jsonl"), side, extra, variant);
    for n in NS {
        let mp = d.join(format!("mem{n}.jsonl"));
        let sp = d.join(format!("stream{n}.jsonl"));
        let f = threads(n, extra);
        let mem = export_to(&mp, side, &as_strs(&f), variant);
        let mut fs_ = f.clone();
        fs_.push("--stream".to_owned());
        let st = export_to(&sp, side, &as_strs(&fs_), variant);
        assert_eq!(mem.code, 0, "{variant} n={n} memory: {}", mem.text);
        assert_eq!(st.code, 0, "{variant} n={n} stream: {}", st.text);
        assert_eq!(
            mem.lines().len(),
            want_lines,
            "{variant} n={n}: hand-derived count"
        );
        assert!(
            st.raw == mem.raw,
            "{variant} n={n}: stream != in-memory partitioned"
        );
        if seq {
            assert_eq!(sq.code, 0, "{variant} sequential: {}", sq.text);
            assert!(st.raw == sq.raw, "{variant} n={n}: stream != sequential");
        }
        for k in ["graphs_complete", "graphs_blocked"] {
            assert_eq!(meas(&st.text, k), meas(&mem.text, k), "{variant} n={n} {k}");
        }
        assert_eq!(
            exported_lines(&st.text),
            exported_lines(&mem.text),
            "{variant} n={n}"
        );
        no_leftovers(&sp);
    }
}

#[test]
fn identity_mixed_both_sides_and_options() {
    identical_p("spec", "mixed", 4, true, &[]);
    identical_p("impl", "mixed", 4, true, &[]);
    identical_p(
        "spec",
        "mixed",
        6,
        true,
        &["--program", "P", "--size", "S", "--model", "bag"],
    );
}

#[test]
fn identity_invisible_threads_and_sets() {
    identical_p("spec", "invis", 2, true, &[]);
    identical_p("spec", "sets", 2, true, &[]);
}

#[test]
fn identity_thread_id_payloads_against_partitioned() {
    identical_p("spec", "tids", 2, false, &[]);
    identical_p("spec", "mixtids", 2, false, &[]);
    // Per-graph thread names: no conflict under the partitioned export, either way.
    identical_p("spec", "late-a", 2, false, &[]);
    identical_p("spec", "late-b", 2, false, &[]);
}

#[test]
fn identity_many_lines() {
    identical_p("spec", "many", 1024, true, &[]);
}

#[test]
fn identity_more_lines_than_flush_entries() {
    identical_p("spec", "many13", 8192, true, &[]);
}

#[test]
fn identity_same_shape_alike_rendering() {
    // The partitioned export's documented difference: not refused; `--stream` agrees.
    identical_p("spec", "alike", 1, false, &[]);
}

// ------------------------------------------------------------------ item 3 --

fn both_refuse_p(variant: &str, n: &str) -> (Ex, Ex, PathBuf) {
    let d = scratch();
    let (mp, sp) = (d.join("mem.jsonl"), d.join("stream.jsonl"));
    let mem = export_to(&mp, "spec", &["--threads", n], variant);
    let st = export_to(&sp, "spec", &["--threads", n, "--stream"], variant);
    assert_eq!(
        mem.code, 2,
        "{variant} n={n}: memory must refuse: {}",
        mem.text
    );
    assert_eq!(
        st.code, 2,
        "{variant} n={n}: stream must refuse: {}",
        st.text
    );
    assert!(
        st.raw.is_none(),
        "{variant} n={n}: a refused stream export wrote a file"
    );
    (mem, st, sp)
}

#[test]
fn collision_across_shapes_refused() {
    for n in NS {
        let (mem, st, _) = both_refuse_p("i32u32", n);
        assert!(
            mem.text.contains("two entries render the same line"),
            "{}",
            mem.text
        );
        assert!(
            st.text.contains("two entries render the same line"),
            "{}",
            st.text
        );
    }
}

#[test]
fn encoding_and_payload_refusals() {
    for v in ["undset", "map", "payload"] {
        for n in NS {
            both_refuse_p(v, n);
        }
    }
}

/// Item 3: a refused `--stream --threads N` leaves no `<out>.tmp` or `<out>.chunks`, checked
/// right after the call returns. Every (program, N) is tried; the failing ones are listed, and
/// for each it is recorded whether the directory is gone a second later (a spill dropped late by
/// the pool's threads, which keep their cached `Must`s and so the export's shared state).
#[test]
fn refusal_leaves_no_chunks() {
    let mut left = Vec::new();
    for v in ["i32u32", "undset", "payload"] {
        for n in NS {
            let (_, _, sp) = both_refuse_p(v, n);
            assert!(!with_suffix(&sp, ".tmp").exists(), "{v} n={n}: .tmp left");
            let chunks = with_suffix(&sp, ".chunks");
            if chunks.exists() {
                left.push((v, n, chunks));
            }
        }
    }
    std::thread::sleep(std::time::Duration::from_secs(1));
    let report: Vec<String> = left
        .iter()
        .map(|(v, n, c)| format!("{v} n={n} (still there after 1 s: {})", c.exists()))
        .collect();
    assert!(
        left.is_empty(),
        "<out>.chunks left behind right after the refusal: {report:?}"
    );
}

/// A refused run followed by a good one to the same `--out`, in one process: the second must
/// succeed with the in-memory partitioned bytes (a spill of the first run that outlives it must
/// not touch the second run's chunk directory).
#[test]
fn good_run_after_a_refused_run_same_out() {
    for n in NS {
        let d = scratch();
        let out = d.join("o.jsonl");
        let bad = export_to(&out, "spec", &["--threads", n, "--stream"], "i32u32");
        assert_eq!(bad.code, 2, "{}", bad.text);
        let good = export_to(&out, "spec", &["--threads", n, "--stream"], "many");
        let mem = export_to(&d.join("m.jsonl"), "spec", &["--threads", n], "many");
        assert_eq!(good.code, 0, "n={n}: {}", good.text);
        assert!(good.raw == mem.raw, "n={n}");
        no_leftovers(&out);
    }
}

#[test]
fn failure_cleanup_out_is_a_directory() {
    for n in NS {
        let d = scratch();
        let out = d.join("isdir");
        std::fs::create_dir_all(&out).unwrap();
        let st = export_to(&out, "spec", &["--threads", n, "--stream"], "mixed");
        assert_eq!(st.code, 2, "{}", st.text);
        assert!(out.is_dir());
        no_leftovers(&out);
    }
}

#[test]
fn failure_cleanup_missing_directory() {
    for n in NS {
        let d = scratch();
        let out = d.join("nodir").join("o.jsonl");
        let mem = export_to(&out, "spec", &["--threads", n], "mixed");
        assert_eq!(mem.code, 2, "control: {}", mem.text);
        let st = export_to(&out, "spec", &["--threads", n, "--stream"], "mixed");
        assert_eq!(st.code, 2, "{}", st.text);
        assert!(!d.join("nodir").exists());
    }
}

#[test]
fn existing_output_replaced_and_stale_chunks_ignored() {
    let d = scratch();
    let out = d.join("o.jsonl");
    std::fs::write(&out, "old\n").unwrap();
    let chunks = with_suffix(&out, ".chunks");
    std::fs::create_dir_all(&chunks).unwrap();
    std::fs::write(chunks.join("000000"), "{\"stale\":1}\n").unwrap();
    let st = export_to(&out, "spec", &["--threads", "4", "--stream"], "mixed");
    let mem = export_to(&d.join("m.jsonl"), "spec", &["--threads", "4"], "mixed");
    assert_eq!((st.code, mem.code), (0, 0));
    assert!(st.raw == mem.raw);
    no_leftovers(&out);
}

#[test]
fn refusals() {
    let d = scratch();
    let out = d.join("r.jsonl");
    let o = out.to_str().unwrap();
    let g = d.join("graphs");
    let gp = g.to_str().unwrap();
    let stream_msg = "--stream requires export and no --graphs";
    let ob_msg = "--only-blocked requires export, --threads 1 and no --graphs";
    let cases: Vec<(Vec<&str>, &str)> = vec![
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--threads",
                "2",
                "--stream",
                "--graphs",
                gp,
                "--",
                "mixed",
            ],
            stream_msg,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--graphs",
                gp,
                "--graphs-limit",
                "0",
                "--threads",
                "4",
                "--stream",
                "--",
                "mixed",
            ],
            stream_msg,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--threads",
                "2",
                "--stream",
                "--only-blocked",
                "--",
                "mixed",
            ],
            ob_msg,
        ),
        (
            vec!["count", "spec", "--threads", "2", "--stream", "--", "mixed"],
            stream_msg,
        ),
        (
            vec!["conf", "--threads", "2", "--stream", "--", "mixed"],
            stream_msg,
        ),
    ];
    for (a, msg) in cases {
        let (t, c) = cli(&a);
        assert_eq!(c, 2, "{a:?}: {t}");
        assert!(t.contains(msg), "{a:?}: {t}");
    }
    assert!(!out.exists());
    no_leftovers(&out);
    assert!(!g.exists());
}

/// The race behind a late spill drop, stressed: refused run then good run to one `--out`,
/// back to back, 25 times per N. Every good run must succeed with the in-memory bytes.
#[test]
fn good_run_after_a_refused_run_same_out_repeated() {
    let mut bad_runs = Vec::new();
    for n in NS {
        let d = scratch();
        let out = d.join("o.jsonl");
        let mem = export_to(&d.join("m.jsonl"), "spec", &["--threads", n], "many");
        for i in 0..25 {
            let v = ["i32u32", "undset", "payload"][i % 3];
            let bad = export_to(&out, "spec", &["--threads", n, "--stream"], v);
            assert_eq!(bad.code, 2, "{}", bad.text);
            let good = export_to(&out, "spec", &["--threads", n, "--stream"], "many");
            if good.code != 0 || good.raw != mem.raw {
                bad_runs.push(format!(
                    "n={n} i={i} after {v}: exit {} {}",
                    good.code,
                    good.text.lines().next().unwrap_or("")
                ));
            }
            let _ = std::fs::remove_file(&out);
        }
    }
    assert!(bad_runs.is_empty(), "{bad_runs:#?}");
}

/// The child's part: one `run_cli`, then `process::exit`, as a program's `main` does.
#[test]
fn child_process_entry() {
    let Ok(_) = std::env::var("WG_CHILD") else {
        return;
    };
    let args = std::env::var("WG_ARGS").unwrap();
    let args: Vec<String> = args.split('\u{1f}').map(str::to_owned).collect();
    let (text, code) = run_cli(&program(), &args);
    std::fs::write(std::env::var("WG_OUT").unwrap(), text).unwrap();
    std::process::exit(code.into());
}

/// Item 3 as a real program sees it: one refused `--stream --threads N` per process, which
/// then exits. No `<out>.chunks` may remain after the process is gone.
#[test]
fn refusal_in_its_own_process_leaves_no_chunks() {
    let mut left = Vec::new();
    for v in ["i32u32", "undset", "payload"] {
        for n in NS {
            let d = scratch();
            let bin = child_binary(&d, "tf_sp");
            let out = d.join("o.jsonl");
            let (t, _, c) = child(
                &bin,
                v,
                &[
                    "export",
                    "spec",
                    "--out",
                    out.to_str().unwrap(),
                    "--threads",
                    n,
                    "--stream",
                    "--",
                    v,
                ],
            );
            assert_eq!(c, 2, "{v} n={n}: {t}");
            assert!(
                !out.exists() && !with_suffix(&out, ".tmp").exists(),
                "{v} n={n}"
            );
            if with_suffix(&out, ".chunks").exists() {
                left.push(format!(
                    "{v} n={n}: {}",
                    with_suffix(&out, ".chunks").display()
                ));
            }
        }
    }
    assert!(
        left.is_empty(),
        "<out>.chunks left after the process exited: {left:#?}"
    );
}

/// A panic unwinding through `--stream --threads N` (caught here around `run_cli`), then a good
/// export to the same `--out` in the same process: it succeeds, byte-identical to the in-memory
/// partitioned export; no `<out>.chunks` after either call returns.
#[test]
fn panic_then_good_run_same_out() {
    for n in NS {
        for i in 0..10 {
            let d = scratch();
            let out = d.join("o.jsonl");
            let o = out.to_str().unwrap().to_owned();
            let r = std::panic::catch_unwind(|| {
                let a: Vec<String> = [
                    "export",
                    "spec",
                    "--out",
                    &o,
                    "--threads",
                    n,
                    "--stream",
                    "--",
                    "boom",
                ]
                .iter()
                .map(|s| s.to_string())
                .collect();
                run_cli(&program(), &a)
            });
            println!(
                "n={n} i={i}: boom run: {:?}",
                r.as_ref()
                    .map(|(t, c)| (c, t.lines().next().map(str::to_owned)))
            );
            if let Ok((_, c)) = &r {
                assert_eq!(*c, 2, "n={n} i={i}: a boom run that returns must refuse");
            }
            assert!(!out.exists(), "n={n} i={i}: a file was written");
            no_leftovers(&out);
            let good = export_to(&out, "spec", &["--threads", n, "--stream"], "many");
            let mem = export_to(&d.join("m.jsonl"), "spec", &["--threads", n], "many");
            assert_eq!(good.code, 0, "n={n} i={i}: {}", good.text);
            assert!(good.raw == mem.raw, "n={n} i={i}");
            no_leftovers(&out);
        }
    }
}
