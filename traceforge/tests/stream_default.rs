//! `export` with `--threads 1` and no `--graphs`
//! streams by default; `--in-memory` restores the in-memory index (export only, not with
//! `--stream`); `--graphs` and `--threads N` are unchanged; an existing `<out>.chunks` is removed
//! only when it is a directory holding nothing but the spill's own file names (`NNNNNN`,
//! `mPPP-NNNNNN`, either with `.tmp`; an empty directory counts), anything else refuses the
//! export with "exists and is not a chunk directory left by an export". Tested from those texts.
//! Programs are `stream_export.rs`'s (copied).
#![allow(dead_code)]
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
    // The sequential export streams by default; the in-memory reference is
    // `--in-memory`.
    let mut mf = flags.to_vec();
    mf.push("--in-memory");
    let mem = export_to(&mp, side, &mf, variant);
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

const STALE: &str = "exists and is not a chunk directory left by an export; remove it";

fn same_stats(a: &Ex, b: &Ex, what: &str) {
    for k in ["graphs_complete", "graphs_blocked"] {
        assert_eq!(meas(&a.text, k), meas(&b.text, k), "{what}: {k}");
    }
    assert_eq!(exported_lines(&a.text), exported_lines(&b.text), "{what}");
}

// ------------------------------------------------- default vs --in-memory --

#[test]
fn default_equals_in_memory_and_explicit_stream() {
    let cases: &[(&str, &[&str])] = &[
        ("mixed", &[]),
        ("tids", &[]),
        ("mixtids", &[]),
        ("invis", &[]),
        ("sets", &[]),
        ("many", &[]),
        ("late-a", &["--seed", "1"]),
        ("mixed", &["--only-blocked"]),
        ("none", &["--only-blocked"]),
        (
            "mixed",
            &["--program", "P", "--size", "S", "--model", "bag"],
        ),
    ];
    for (v, flags) in cases {
        for side in ["spec", "impl"] {
            let what = format!("{side} {v} {flags:?}");
            let d = scratch();
            let def = export_to(&d.join("def.jsonl"), side, flags, v);
            let mut m = flags.to_vec();
            m.push("--in-memory");
            let mem = export_to(&d.join("mem.jsonl"), side, &m, v);
            let mut s = flags.to_vec();
            s.push("--stream");
            let st = export_to(&d.join("st.jsonl"), side, &s, v);
            if *v == "late-a" {
                // Refused by both (a thread-name conflict): the default refuses too.
                assert_eq!((def.code, mem.code, st.code), (2, 2, 2), "{what}");
                assert!(def.raw.is_none());
                no_leftovers(&d.join("def.jsonl"));
                continue;
            }
            assert_eq!(
                (def.code, mem.code, st.code),
                (0, 0, 0),
                "{what}: {}",
                def.text
            );
            assert!(def.raw == mem.raw, "{what}: default != --in-memory");
            assert!(def.raw == st.raw, "{what}: default != --stream");
            same_stats(&def, &mem, &what);
            no_leftovers(&d.join("def.jsonl"));
        }
    }
}

/// The documented difference, now the default's: two unequal summaries of one shape that render
/// alike are refused by `--in-memory`, not by the default.
#[test]
fn documented_difference_is_the_defaults() {
    let d = scratch();
    let def = export_to(&d.join("def.jsonl"), "spec", &[], "alike");
    let mem = export_to(&d.join("mem.jsonl"), "spec", &["--in-memory"], "alike");
    assert_eq!(def.code, 0, "{}", def.text);
    assert_eq!(def.lines().len(), 1);
    assert_eq!(mem.code, 2, "{}", mem.text);
    assert!(
        mem.text.contains("two entries render the same line"),
        "{}",
        mem.text
    );
}

/// Which path each option set takes, observed through a junk `<out>.chunks` (which only the
/// stream's spill looks at): the default and `--stream` (also with `--threads N`) refuse;
/// `--in-memory`, `--graphs` and `--threads N` alone do not, and leave the junk untouched.
#[test]
fn which_options_stream() {
    let gp = |d: &Path| d.join("g.graphs.jsonl").to_str().unwrap().to_owned();
    let cases: Vec<(&str, Vec<String>, bool)> = vec![
        ("default", vec![], true),
        ("--stream", vec!["--stream".into()], true),
        (
            "--threads 2 --stream",
            vec!["--threads".into(), "2".into(), "--stream".into()],
            true,
        ),
        ("--only-blocked", vec!["--only-blocked".into()], true),
        ("--in-memory", vec!["--in-memory".into()], false),
        (
            "--in-memory --only-blocked",
            vec!["--in-memory".into(), "--only-blocked".into()],
            false,
        ),
        ("--threads 2", vec!["--threads".into(), "2".into()], false),
        (
            "--in-memory --threads 2",
            vec!["--in-memory".into(), "--threads".into(), "2".into()],
            false,
        ),
        ("--graphs", vec!["--graphs".into(), "@G".into()], false),
        (
            "--in-memory --graphs",
            vec!["--in-memory".into(), "--graphs".into(), "@G".into()],
            false,
        ),
    ];
    for (what, flags, streams) in cases {
        let d = scratch();
        let out = d.join("o.jsonl");
        let junk = with_suffix(&out, ".chunks");
        std::fs::create_dir(&junk).unwrap();
        std::fs::write(junk.join("mine.txt"), "keep me\n").unwrap();
        let g = gp(&d);
        let f: Vec<&str> = flags
            .iter()
            .map(|s| if s == "@G" { g.as_str() } else { s.as_str() })
            .collect();
        let ex = export_to(&out, "spec", &f, "mixed");
        if streams {
            assert_eq!(ex.code, 2, "{what}: {}", ex.text);
            assert!(ex.text.contains(STALE), "{what}: {}", ex.text);
            assert!(!out.exists(), "{what}: wrote the output");
        } else {
            assert_eq!(ex.code, 0, "{what}: {}", ex.text);
            let want = if what.contains("--only-blocked") {
                2
            } else {
                4
            };
            assert_eq!(ex.lines().len(), want, "{what}");
        }
        assert_eq!(
            std::fs::read_to_string(junk.join("mine.txt")).unwrap(),
            "keep me\n",
            "{what}: junk touched"
        );
        assert_eq!(std::fs::read_dir(&junk).unwrap().count(), 1, "{what}");
    }
}

// --------------------------------------------------------------- refusals --

#[test]
fn in_memory_refusals() {
    let d = scratch();
    let out = d.join("r.jsonl");
    let o = out.to_str().unwrap();
    let spec = d.join("spec.jsonl");
    assert_eq!(export_to(&spec, "spec", &[], "mixed").code, 0);
    let s = spec.to_str().unwrap();
    let msg = "--in-memory requires export and not --stream";
    let cases: Vec<(Vec<&str>, &str)> = vec![
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--in-memory",
                "--stream",
                "--",
                "mixed",
            ],
            msg,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--stream",
                "--in-memory",
                "--",
                "mixed",
            ],
            msg,
        ),
        (
            vec![
                "export",
                "spec",
                "--out",
                o,
                "--in-memory",
                "--stream",
                "--threads",
                "2",
                "--",
                "mixed",
            ],
            msg,
        ),
        (vec!["count", "spec", "--in-memory", "--", "mixed"], msg),
        (
            vec![
                "count",
                "impl",
                "--in-memory",
                "--threads",
                "2",
                "--",
                "mixed",
            ],
            msg,
        ),
        (vec!["conf", "--in-memory", "--", "mixed"], msg),
        (
            vec!["online", "--spec", s, "--in-memory", "--", "mixed"],
            msg,
        ),
    ];
    // `online`: the rule above answers first (the `online` foreign-option list, which also
    // names `--in-memory`, is not reached).
    for (a, m) in cases {
        let (t, c) = cli(&a);
        assert_eq!(c, 2, "{a:?}: {t}");
        assert!(t.contains(m), "{a:?}: {t}");
    }
    assert!(!out.exists());
    no_leftovers(&out);
    // After `--`, `--in-memory` is a program argument.
    let (t, c) = cli(&["export", "spec", "--out", o, "--", "none", "--in-memory"]);
    assert_eq!(c, 0, "{t}");
}

// ---------------------------------------------------- the stale directory --

/// A snapshot of a tree: every path (relative), its kind, and a file's bytes or a link's target.
fn snapshot(root: &Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    fn walk(root: &Path, p: &Path, out: &mut Vec<(String, String)>) {
        let m = std::fs::symlink_metadata(p).unwrap();
        let rel = p.strip_prefix(root).unwrap().display().to_string();
        if m.file_type().is_symlink() {
            out.push((
                rel,
                format!("link -> {}", std::fs::read_link(p).unwrap().display()),
            ));
        } else if m.is_dir() {
            out.push((rel, "dir".into()));
            let mut es: Vec<_> = std::fs::read_dir(p)
                .unwrap()
                .flatten()
                .map(|e| e.path())
                .collect();
            es.sort();
            for e in es {
                walk(root, &e, out);
            }
        } else if m.is_file() {
            out.push((rel, format!("file {:?}", std::fs::read(p).unwrap())));
        } else {
            out.push((rel, "other".into()));
        }
    }
    walk(root, root, &mut out);
    out
}

fn mkfifo(p: &Path) -> bool {
    std::process::Command::new("mkfifo")
        .arg(p)
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

/// Sets up `<out>.chunks` by `make`, runs the export with `flags`, and checks the outcome: an
/// accepted shape is replaced (export ok, no `.chunks` after); a refused one refuses (exit 2,
/// the message), and the whole scratch tree is unchanged but for nothing.
fn stale_case(
    name: &str,
    make: &dyn Fn(&Path, &Path),
    accepted: bool,
    flags: &[&str],
) -> Option<String> {
    let d = scratch();
    let out = d.join("o.jsonl");
    std::fs::write(&out, "OLD\n").unwrap();
    // Neighbours that must survive in every case.
    std::fs::write(d.join("o.jsonl.chunks2"), "neighbour\n").unwrap();
    std::fs::create_dir(d.join("elsewhere")).unwrap();
    std::fs::write(d.join("elsewhere").join("000000"), "elsewhere\n").unwrap();
    let chunks = with_suffix(&out, ".chunks");
    make(&chunks, &d);
    let before = snapshot(&d);
    let ex = export_to(&out, "spec", flags, "mixed");
    let after = snapshot(&d);
    let keep = |s: &Vec<(String, String)>| -> Vec<(String, String)> {
        s.iter()
            .filter(|(p, _)| {
                !p.starts_with("o.jsonl.chunks/") && p != "o.jsonl.chunks" && p != "o.jsonl"
            })
            .cloned()
            .collect()
    };
    let what = format!("{name} {flags:?}");
    if keep(&before) != keep(&after) {
        return Some(format!("{what}: something outside <out>.chunks changed"));
    }
    if accepted {
        if ex.code != 0 {
            return Some(format!(
                "{what}: refused: {}",
                ex.text.lines().next().unwrap_or("")
            ));
        }
        if std::fs::symlink_metadata(&chunks).is_ok() {
            return Some(format!("{what}: <out>.chunks left after a good run"));
        }
        if ex.lines().len() != 4 {
            return Some(format!("{what}: {} lines", ex.lines().len()));
        }
    } else {
        if ex.code != 2 || !ex.text.contains(STALE) {
            return Some(format!(
                "{what}: not refused as stale: exit {} {}",
                ex.code,
                ex.text.lines().next().unwrap_or("")
            ));
        }
        if before != after {
            return Some(format!("{what}: the refused directory or the output changed:\nbefore {before:?}\nafter  {after:?}"));
        }
        if std::fs::read_to_string(&out).unwrap() != "OLD\n" {
            return Some(format!("{what}: the existing output changed"));
        }
    }
    None
}

fn files(names: &'static [&'static str]) -> impl Fn(&Path, &Path) {
    move |c: &Path, _: &Path| {
        std::fs::create_dir(c).unwrap();
        for n in names {
            std::fs::write(c.join(n), format!("{{\"stale\":\"{n}\"}}\n")).unwrap();
        }
    }
}

#[test]
fn stale_directory_rules() {
    type Case = (&'static str, Box<dyn Fn(&Path, &Path)>);
    let accepted: Vec<Case> = vec![
        ("empty dir", Box::new(files(&[]))),
        ("one chunk", Box::new(files(&["000000"]))),
        (
            "chunks and tmp",
            Box::new(files(&["000000", "000001", "999999", "123456.tmp"])),
        ),
        (
            "merge files",
            Box::new(files(&["m000-000000", "m123-456789.tmp", "m999-999999"])),
        ),
        (
            "everything",
            Box::new(files(&[
                "000000",
                "000001.tmp",
                "m000-000000",
                "m001-000002.tmp",
            ])),
        ),
        (
            "empty chunk file",
            Box::new(|c: &Path, _: &Path| {
                std::fs::create_dir(c).unwrap();
                std::fs::write(c.join("000003"), "").unwrap();
            }),
        ),
    ];
    let refused: Vec<Case> = vec![
        ("5 digits", Box::new(files(&["00000"]))),
        ("7 digits", Box::new(files(&["0000000"]))),
        ("letters", Box::new(files(&["abcdef"]))),
        (
            "one bad among good",
            Box::new(files(&["000000", "000001", "notes.txt"])),
        ),
        ("hidden", Box::new(files(&[".000000"]))),
        ("upper TMP", Box::new(files(&["000000.TMP"]))),
        ("double tmp", Box::new(files(&["000000.tmp.tmp"]))),
        ("gz suffix", Box::new(files(&["000000.gz"]))),
        ("m two digits", Box::new(files(&["m00-0000000"]))),
        ("m four digits", Box::new(files(&["m0000-00000"]))),
        ("M upper", Box::new(files(&["M000-000000"]))),
        ("m underscore", Box::new(files(&["m000_000000"]))),
        ("m short tail", Box::new(files(&["m000-00000"]))),
        ("m long tail", Box::new(files(&["m000-0000000"]))),
        ("m letters", Box::new(files(&["m00a-000000"]))),
        ("non-ascii digits", Box::new(files(&["٠٠٠٠٠٠"]))),
        (
            "subdir named like a chunk",
            Box::new(|c: &Path, _: &Path| {
                std::fs::create_dir(c).unwrap();
                std::fs::create_dir(c.join("000000")).unwrap();
                std::fs::write(c.join("000000").join("x"), "inner\n").unwrap();
            }),
        ),
        (
            "symlink entry to a file",
            Box::new(|c: &Path, d: &Path| {
                std::fs::create_dir(c).unwrap();
                std::fs::write(d.join("target.txt"), "target\n").unwrap();
                std::os::unix::fs::symlink(d.join("target.txt"), c.join("000000")).unwrap();
            }),
        ),
        (
            "symlink entry to a dir",
            Box::new(|c: &Path, d: &Path| {
                std::fs::create_dir(c).unwrap();
                std::fs::create_dir(d.join("tdir")).unwrap();
                std::fs::write(d.join("tdir").join("000000"), "t\n").unwrap();
                std::os::unix::fs::symlink(d.join("tdir"), c.join("000001")).unwrap();
            }),
        ),
        (
            "plain file at the path",
            Box::new(|c: &Path, _: &Path| {
                std::fs::write(c, "i am a file\n").unwrap();
            }),
        ),
        (
            "empty file at the path",
            Box::new(|c: &Path, _: &Path| {
                std::fs::write(c, "").unwrap();
            }),
        ),
        (
            "symlink at the path to a valid stale dir",
            Box::new(|c: &Path, d: &Path| {
                let t = d.join("real-stale");
                std::fs::create_dir(&t).unwrap();
                std::fs::write(t.join("000000"), "x\n").unwrap();
                std::os::unix::fs::symlink(&t, c).unwrap();
            }),
        ),
        (
            "dangling symlink at the path",
            Box::new(|c: &Path, d: &Path| {
                std::os::unix::fs::symlink(d.join("nowhere"), c).unwrap();
            }),
        ),
        (
            "fifo entry",
            Box::new(|c: &Path, _: &Path| {
                std::fs::create_dir(c).unwrap();
                assert!(mkfifo(&c.join("000000")), "mkfifo");
            }),
        ),
    ];
    let mut failures = Vec::new();
    for flags in [
        &[][..],
        &["--stream"],
        &["--threads", "2", "--stream"],
        &["--only-blocked"],
    ] {
        for (name, make) in &accepted {
            if let Some(f) = stale_case(name, make.as_ref(), true, flags) {
                failures.push(f);
            }
        }
        for (name, make) in &refused {
            if let Some(f) = stale_case(name, make.as_ref(), false, flags) {
                failures.push(f);
            }
        }
    }
    // `--only-blocked` writes 2 lines, not 4: those accepted cases report a count, not a failure.
    failures.retain(|f| !(f.contains("--only-blocked") && f.ends_with(" 2 lines")));
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// A stale directory left by a killed run, as the spill itself writes it (a gz-less output with
/// real chunk bytes): the next run replaces it and its output equals `--in-memory`'s.
#[test]
fn next_run_replaces_a_real_stale_directory() {
    let d = scratch();
    let out = d.join("o.jsonl");
    let chunks = with_suffix(&out, ".chunks");
    std::fs::create_dir(&chunks).unwrap();
    std::fs::write(
        chunks.join("000000"),
        "{\"statuses\":{\"v\":\"done\"},\"words\":{\"v\":[]},\"counts\":[]}\n",
    )
    .unwrap();
    std::fs::write(chunks.join("m000-000000.tmp"), "{\"half").unwrap();
    let def = export_to(&out, "spec", &[], "mixed");
    let mem = export_to(&d.join("m.jsonl"), "spec", &["--in-memory"], "mixed");
    assert_eq!((def.code, mem.code), (0, 0), "{}", def.text);
    assert!(def.raw == mem.raw, "stale chunks leaked into the output");
    no_leftovers(&out);
}

// ------------------------------------------------------------------ help --

#[test]
fn help_names_the_default_and_in_memory() {
    let (t, c) = cli(&["--help"]);
    assert_eq!(c, 0);
    assert!(t.contains("--in-memory"), "{t}");
    assert!(
        t.contains("--stream (the sequential default without --graphs"),
        "{t}"
    );
}

/// The help's MINOR wording, pinned: sequentially `--in-memory` refuses two unequal summaries of
/// one shape that render alike; the parallel export (`--threads 2`, with or without
/// `--in-memory`) cannot see them and accepts, as the stream does.
#[test]
fn alike_refused_only_by_the_sequential_in_memory_export() {
    let d = scratch();
    let seq = export_to(&d.join("seq.jsonl"), "spec", &["--in-memory"], "alike");
    assert_eq!(seq.code, 2, "{}", seq.text);
    for flags in [
        &["--threads", "2", "--in-memory"][..],
        &["--threads", "2"],
        &["--threads", "2", "--stream"],
    ] {
        let p = export_to(&d.join("p.jsonl"), "spec", flags, "alike");
        assert_eq!(p.code, 0, "{flags:?}: {}", p.text);
        assert_eq!(p.lines().len(), 1, "{flags:?}");
    }
    let (t, _) = cli(&["--help"]);
    let flat = t.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains(
            "sequentially it also refuses two unequal summaries of one shape that render alike, \
             which neither the stream nor the parallel export can see"
        ),
        "{t}"
    );
}
