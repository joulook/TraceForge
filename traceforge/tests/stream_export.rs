//! `export --stream` (feat/e5-valuehash), tested from its contract, not from the code's output.
//! The reference is always the in-memory export of the same program and arguments; the few
//! hand-derived facts (line counts, which runs refuse) are stated at each program.
//!
//! Programs (ARGS[0] selects one; the spec and the implementation are the same body):
//! - `mixed`: visible `a`, `b`; `a` sends `1` or `10`, then by nondet `2`; `b` receives twice.
//!   4 executions, 2 blocked, 4 lines.
//! - `tids`: visible `x`, `y`, `v` spawned in that fixed order; `v` sends itself the id of `x`
//!   or of `y` (nondet). 2 lines, each with a thread name.
//! - `invis`: invisible `h` sends `v` 1 or 2 (nondet), `v` receives. 2 lines.
//! - `sets`: `v` sends itself `{1, 2}` or `{3}` (non-empty `BTreeSet`s). 2 lines.
//! - `many`: `v` sends itself ten nondet bits, one message each. 1024 lines.
//! - `mixtids`: `tids` and plain integers in one run: `v` sends the id of `x`, or `7u32`.
//! - `late-a`/`late-b`: visible `x`, `y`, `v`; by nondet `x` is spawned before `y` or after it,
//!   so one thread number is named `x` in one graph and `y` in the other. In `late-a` only the
//!   x-first graph sends a thread id (the other sends `0u32`); `late-b` the reverse. Whatever
//!   the exploration's order, in one of the two the conflict is learned after the line holding
//!   the thread id was first produced. Both exports must refuse.
//! - `undset`: `v` sends an undeclared empty set: an encoding refusal.
//! - `map`: `v` sends a `BTreeMap`: refused by the format.
//! - `payload`: `v` sends the id of the invisible named thread `h`: a payload refusal.
//! - `i32u32`: `v` sends `1i32` or `1u32`: two signature shapes, one line: `Collision`.
//! - `alike`: `v` sends `W(1)` or `W(2)`; `W`'s `Debug` prints `W(0)` for both, `==` compares
//!   the field: two unequal summaries of one shape that render alike (the documented
//!   difference: the in-memory export refuses, `--stream` writes the one line).
//! - `none`: `v` sends itself `1` and receives it: 1 line, nothing blocks.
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
        "many" => {
            named("v", || {
                for _ in 0..10 {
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

/// Items 1 and 5: byte identity, the counters and the line count.
fn identical(side: &str, flags: &[&str], variant: &str, want_lines: usize) {
    let (mem, st, _) = pair(side, flags, variant);
    assert_eq!(mem.code, 0, "memory: {}", mem.text);
    assert_eq!(st.code, 0, "stream: {}", st.text);
    assert_eq!(mem.lines().len(), want_lines, "hand-derived line count");
    assert!(st.raw == mem.raw, "{variant} {flags:?}: the files differ");
    for k in ["graphs_complete", "graphs_blocked"] {
        assert_eq!(meas(&st.text, k), meas(&mem.text, k), "{k}");
    }
    assert_eq!(exported_lines(&st.text), exported_lines(&mem.text));
}

/// Item 4: both refuse, exit 2, nothing written, no leftovers.
fn both_refuse(variant: &str, flags: &[&str]) -> (Ex, Ex) {
    let (mem, st, sp) = pair("spec", flags, variant);
    assert_eq!(mem.code, 2, "memory must refuse: {}", mem.text);
    assert_eq!(st.code, 2, "stream must refuse: {}", st.text);
    assert!(
        st.raw.is_none(),
        "a refused stream export wrote {}",
        sp.display()
    );
    (mem, st)
}

// ------------------------------------------------------------- item 1, 5 --

#[test]
fn byte_identity_mixed_both_sides() {
    identical("spec", &[], "mixed", 4);
    identical("impl", &[], "mixed", 4);
}

#[test]
fn byte_identity_with_only_blocked() {
    identical("spec", &["--only-blocked"], "mixed", 2);
    // Nothing blocks: a header-only file.
    identical("spec", &["--only-blocked"], "none", 0);
    // `--only-blocked --stream` against `--only-blocked` alone, flag order swapped.
    let d = scratch();
    let a = export_to(
        &d.join("a.jsonl"),
        "spec",
        &["--stream", "--only-blocked"],
        "mixed",
    );
    let b = export_to(&d.join("b.jsonl"), "spec", &["--only-blocked"], "mixed");
    assert_eq!((a.code, b.code), (0, 0));
    assert!(a.raw == b.raw);
}

#[test]
fn byte_identity_thread_id_payloads() {
    identical("spec", &[], "tids", 2);
    identical("spec", &[], "mixtids", 2);
}

#[test]
fn byte_identity_invisible_threads_sets_and_options() {
    identical("spec", &[], "invis", 2);
    identical("spec", &[], "sets", 2);
    identical(
        "spec",
        &[
            "--program",
            "P",
            "--size",
            "S",
            "--model",
            "bag",
            "--seed",
            "3",
        ],
        "mixed",
        6,
    );
}

#[test]
fn byte_identity_many_lines() {
    identical("spec", &[], "many", 1024);
}

#[test]
fn stream_over_an_existing_file_and_stale_chunks() {
    let d = scratch();
    let out = d.join("o.jsonl");
    std::fs::write(&out, "old\n").unwrap();
    let chunks = with_suffix(&out, ".chunks");
    std::fs::create_dir_all(&chunks).unwrap();
    std::fs::write(chunks.join("000000"), "{\"stale\":1}\n").unwrap();
    let st = export_to(&out, "spec", &["--stream"], "mixed");
    let mem = export_to(&d.join("m.jsonl"), "spec", &[], "mixed");
    assert_eq!((st.code, mem.code), (0, 0));
    assert!(
        st.raw == mem.raw,
        "stale chunk or old file leaked into the output"
    );
    no_leftovers(&out);
}

// ------------------------------------------------------------------ item 4 --

#[test]
fn thread_name_conflict_learned_late_is_refused() {
    for v in ["late-a", "late-b"] {
        for seed in ["0", "1"] {
            let (mem, st) = both_refuse(v, &["--seed", seed]);
            for t in [&mem.text, &st.text] {
                assert!(t.contains("in one graph and"), "{v} seed {seed}: {t}");
            }
        }
    }
}

#[test]
fn encoding_refusals_are_kept() {
    both_refuse("undset", &[]);
    both_refuse("map", &[]);
}

#[test]
fn payload_refusal_is_kept() {
    let (mem, st) = both_refuse("payload", &[]);
    assert!(
        st.text.contains("not declared payload-nameable"),
        "{}",
        st.text
    );
    assert!(
        mem.text.contains("not declared payload-nameable"),
        "{}",
        mem.text
    );
}

#[test]
fn collision_of_two_shapes_is_kept() {
    let (mem, st) = both_refuse("i32u32", &[]);
    println!(
        "collision: memory `{}` stream `{}`",
        mem.text.lines().next().unwrap(),
        st.text.lines().next().unwrap()
    );
}

#[test]
fn documented_difference_unequal_summaries_rendering_alike() {
    let (mem, st, _) = pair("spec", &[], "alike");
    assert_eq!(mem.code, 2, "the in-memory export refuses: {}", mem.text);
    assert_eq!(st.code, 0, "--stream writes the one line: {}", st.text);
    assert_eq!(st.lines().len(), 1, "{:?}", st.lines());
    assert_eq!(meas(&st.text, "graphs_complete"), "2");
}

// --------------------------------------------------------------- cleanup --

#[test]
fn failure_cleanup_out_is_a_directory() {
    let d = scratch();
    let out = d.join("isdir");
    std::fs::create_dir_all(&out).unwrap();
    let st = export_to(&out, "spec", &["--stream"], "mixed");
    assert_eq!(st.code, 2, "{}", st.text);
    assert!(out.is_dir());
    no_leftovers(&out);
    let mem = export_to(&out, "spec", &[], "mixed");
    assert_eq!(mem.code, 2, "control: {}", mem.text);
    no_leftovers(&out);
}

#[test]
fn failure_cleanup_read_only_directory() {
    use std::os::unix::fs::PermissionsExt;
    let d = scratch();
    let ro = d.join("ro");
    std::fs::create_dir_all(&ro).unwrap();
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).unwrap();
    let out = ro.join("o.jsonl");
    let st = export_to(&out, "spec", &["--stream"], "mixed");
    let mem = export_to(&out, "spec", &[], "mixed");
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(mem.code, 2, "control: {}", mem.text);
    assert_eq!(st.code, 2, "{}", st.text);
    assert!(!out.exists());
    no_leftovers(&out);
}

/// The in-memory export refuses an `--out` in a directory that does not exist; so must
/// `--stream` (item 4), and it must not leave the directory behind.
#[test]
fn failure_cleanup_missing_directory() {
    let d = scratch();
    let out = d.join("nodir").join("o.jsonl");
    let mem = export_to(&out, "spec", &[], "mixed");
    assert_eq!(mem.code, 2, "control: {}", mem.text);
    let st = export_to(&out, "spec", &["--stream"], "mixed");
    let created = d.join("nodir").exists();
    assert_eq!(
        st.code, 2,
        "stream must refuse a missing directory: {} (created dir: {created})",
        st.text
    );
    no_leftovers(&out);
    assert!(
        !created,
        "--stream created the missing directory {}",
        d.join("nodir").display()
    );
}

/// A refusal after the run (encoding, payload, collision) leaves no `<out>.chunks` (item 2).
#[test]
fn failure_cleanup_after_a_refusal() {
    for v in ["undset", "payload", "i32u32", "late-a"] {
        let d = scratch();
        let out = d.join("o.jsonl");
        let st = export_to(&out, "spec", &["--stream"], v);
        assert_eq!(st.code, 2, "{v}: {}", st.text);
        assert!(!out.exists(), "{v}");
        no_leftovers(&out);
    }
}

// ------------------------------------------------------------------ item 3 --

#[test]
fn refusals() {
    const MSG: &str = "--stream requires export, --threads 1 and no --graphs";
    let d = scratch();
    let out = d.join("r.jsonl");
    let o = out.to_str().unwrap();
    let spec = d.join("spec.jsonl");
    let s = spec.to_str().unwrap();
    let g = d.join("graphs");
    let gp = g.to_str().unwrap();
    assert_eq!(export_to(&spec, "spec", &[], "mixed").code, 0);
    let cases: Vec<Vec<&str>> = vec![
        vec!["count", "spec", "--stream", "--", "mixed"],
        vec!["count", "impl", "--stream", "--", "mixed"],
        vec!["conf", "--stream", "--", "mixed"],
        vec!["online", "--spec", s, "--stream", "--", "mixed"],
        vec![
            "export",
            "spec",
            "--out",
            o,
            "--threads",
            "2",
            "--stream",
            "--",
            "mixed",
        ],
        vec![
            "export",
            "spec",
            "--stream",
            "--threads",
            "2",
            "--out",
            o,
            "--",
            "mixed",
        ],
        vec![
            "export", "spec", "--out", o, "--stream", "--graphs", gp, "--", "mixed",
        ],
        vec![
            "export", "impl", "--out", o, "--graphs", gp, "--stream", "--", "mixed",
        ],
    ];
    for a in cases {
        let (t, c) = cli(&a);
        assert_eq!(c, 2, "{a:?}: {t}");
        assert!(t.contains(MSG), "{a:?}: {t}");
    }
    assert!(!out.exists());
    no_leftovers(&out);
    assert!(!g.exists());
    // After `--`, `--stream` is a program argument.
    let (t, c) = cli(&["export", "spec", "--out", o, "--", "none", "--stream"]);
    assert_eq!(c, 0, "{t}");
}
