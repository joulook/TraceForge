//! Gzip-compressed summary files, tested from the design note,
//! not from the code's output. A summary path ending in `.gz` is written
//! through gzip (level 6, mtime 0, no name); readers detect gzip by the first two bytes and
//! decompress; truncated or corrupt streams are refused, never read as a shorter file.
//!
//! References are the plain files of the same ARGS; decompression in the test is `gzip -dc`
//! (the note's `zcat`), with `flate2`'s `MultiGzDecoder` as a cross-check. Programs are
//! `stream_export.rs`'s (copied).
#![allow(dead_code)]
mod wg_common;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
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

// ------------------------------------------------------------------ helpers --

fn gunzip(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    flate2::read::MultiGzDecoder::new(bytes)
        .read_to_end(&mut out)
        .expect("flate2 decode");
    out
}

/// `gzip -dc FILE` (the note's `zcat`): its stdout, or None if it fails.
fn zcat(p: &Path) -> Option<Vec<u8>> {
    let o = Command::new("gzip").arg("-dc").arg(p).output().ok()?;
    o.status.success().then_some(o.stdout)
}

fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

/// Every export variant of the note: (name, flags).
const VARIANTS: &[(&str, &[&str])] = &[
    ("seq", &[]),
    ("threads2", &["--threads", "2"]),
    ("threads4", &["--threads", "4"]),
    ("stream", &["--stream"]),
    ("stream-threads2", &["--stream", "--threads", "2"]),
    ("stream-threads4", &["--stream", "--threads", "4"]),
    ("only-blocked", &["--only-blocked"]),
    ("only-blocked-stream", &["--only-blocked", "--stream"]),
];

/// The gzip header fields the note fixes: method 8, no flags (no name, comment, extra), mtime 0.
fn check_gzip_header(b: &[u8], what: &str) {
    assert!(b.len() > 18, "{what}: {} bytes", b.len());
    assert_eq!(&b[..2], &[0x1f, 0x8b], "{what}: magic");
    assert_eq!(b[2], 8, "{what}: deflate");
    assert_eq!(b[3], 0, "{what}: FLG (no name/comment/extra)");
    assert_eq!(&b[4..8], &[0, 0, 0, 0], "{what}: mtime 0");
}

// ----------------------------------------------------------------- item 1 --

#[test]
fn every_export_variant_decompresses_to_the_plain_bytes_and_is_deterministic() {
    for variant in ["mixed", "many", "invis", "sets", "tids"] {
        for (name, flags) in VARIANTS {
            if variant == "tids" && name.contains("only-blocked") {
                continue;
            }
            let what = format!("{variant} {name}");
            let d = scratch();
            let plain = export_to(&d.join("p.jsonl"), "spec", flags, variant);
            let gz1 = export_to(&d.join("a.jsonl.gz"), "spec", flags, variant);
            let gz2 = export_to(&d.join("b.jsonl.gz"), "spec", flags, variant);
            assert_eq!(
                (plain.code, gz1.code, gz2.code),
                (0, 0, 0),
                "{what}: {}",
                gz1.text
            );
            let (p, g1, g2) = (plain.raw.unwrap(), gz1.raw.unwrap(), gz2.raw.unwrap());
            check_gzip_header(&g1, &what);
            assert_eq!(
                zcat(&d.join("a.jsonl.gz")).expect("gzip -dc"),
                p,
                "{what}: zcat = plain"
            );
            assert_eq!(gunzip(&g1), p, "{what}: flate2 = plain");
            assert_eq!(g1, g2, "{what}: written twice, identical .gz bytes");
            assert!(
                g1.len() < p.len() || p.len() < 300,
                "{what}: {} >= {}",
                g1.len(),
                p.len()
            );
            assert_eq!(
                exported_lines(&gz1.text),
                exported_lines(&plain.text),
                "{what}"
            );
            for k in ["graphs_complete", "graphs_blocked"] {
                assert_eq!(meas(&gz1.text, k), meas(&plain.text, k), "{what} {k}");
            }
            no_leftovers(&d.join("a.jsonl.gz"));
        }
    }
}

#[test]
fn online_out_gz_decompresses_to_the_plain_report() {
    let d = scratch();
    let spec = d.join("spec.jsonl");
    assert_eq!(export_to(&spec, "spec", &[], "mixed").code, 0);
    let run = |out: &Path| {
        cli(&[
            "online",
            "--spec",
            spec.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--",
            "mixed",
        ])
    };
    let (tp, cp) = run(&d.join("o.jsonl"));
    let (tg, cg) = run(&d.join("o.jsonl.gz"));
    assert_eq!(cp, cg, "{tp}\n{tg}");
    let p = std::fs::read(d.join("o.jsonl")).unwrap();
    let g = std::fs::read(d.join("o.jsonl.gz")).unwrap();
    check_gzip_header(&g, "online --out");
    assert_eq!(gunzip(&g), p);
    assert_eq!(zcat(&d.join("o.jsonl.gz")).unwrap(), p);
}

// ----------------------------------------------------------------- item 2 --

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
    println!(
        "conf-join {args:?}: exit {}\n--- stdout\n{}--- stderr\n{}---",
        r.2, r.0, r.1
    );
    r
}

/// `first miss: iteration I, T ms` (or `first miss: T ms`) with the running time `T` replaced
/// by `T`; the line and its iteration stay. Any other line is unchanged.
fn mask_first_miss_ms(l: &str) -> String {
    let time = |t: &str| !t.is_empty() && t.chars().all(|c| c.is_ascii_digit());
    if let Some(r) = l.strip_prefix("first miss: ").and_then(|r| r.strip_suffix(" ms")) {
        match r.rsplit_once(", ") {
            Some((it, t)) if time(t) => return format!("first miss: {it}, T ms"),
            None if time(r) => return "first miss: T ms".to_owned(),
            _ => {}
        }
    }
    l.to_owned()
}

#[test]
fn mask_first_miss_ms_keeps_the_iteration() {
    let m = mask_first_miss_ms;
    assert_eq!(m("first miss: iteration 3, 12 ms"), "first miss: iteration 3, T ms");
    assert_eq!(m("first miss: iteration 3, 13 ms"), m("first miss: iteration 3, 12 ms"));
    assert_ne!(m("first miss: iteration 4, 12 ms"), m("first miss: iteration 3, 12 ms"));
    assert_eq!(m("first miss: 7 ms"), "first miss: T ms");
    for l in ["first miss: iteration 3, x ms", "miss: iteration 3, 12 ms", "verdict: 12 ms"] {
        assert_eq!(m(l), l);
    }
}

/// Output with the directory replaced by `D` and the measurement block (timings, memory) cut;
/// in the first-miss line only the running time is masked.
fn masked(s: &str, dir: &Path) -> String {
    let s = s.replace(dir.to_str().unwrap(), "D");
    let s = s.split("--- measurements").next().unwrap().to_owned();
    s.lines()
        .filter(|l| !l.contains("_ms") && !l.contains("rss") && !l.contains("wall"))
        .map(mask_first_miss_ms)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Four directories with `spec.jsonl` and `impl.jsonl`, plain or gzip (by content, same names).
fn four_dirs(spec_variant: &str, impl_variant: &str) -> Vec<(String, PathBuf)> {
    let src = scratch();
    for (side, v) in [("spec", spec_variant), ("impl", impl_variant)] {
        assert_eq!(
            export_to(&src.join(format!("{side}.jsonl")), side, &[], v).code,
            0
        );
        assert_eq!(
            export_to(&src.join(format!("{side}.jsonl.gz")), side, &[], v).code,
            0
        );
    }
    let mut out = Vec::new();
    for (sg, ig) in [(false, false), (true, false), (false, true), (true, true)] {
        let d = scratch();
        for (side, gz) in [("spec", sg), ("impl", ig)] {
            let from = src.join(format!("{side}.jsonl{}", if gz { ".gz" } else { "" }));
            std::fs::copy(from, d.join(format!("{side}.jsonl"))).unwrap();
        }
        out.push((
            format!(
                "spec {} impl {}",
                if sg { "gz" } else { "plain" },
                if ig { "gz" } else { "plain" }
            ),
            d,
        ));
    }
    out
}

#[test]
fn conf_join_mixed_inputs_give_identical_output() {
    // (spec, impl, expected exit by hand): equal programs conform (0); `many` against a spec
    // that is `mixed`'s visible set is refused by pairing (visible differs) -> use same visible:
    // `invis` spec (v receives 1 or 2) against `sets` impl (v sends/receives sets): violation (1).
    for (sv, iv, want) in [
        ("mixed", "mixed", 0),
        ("many", "many", 0),
        ("invis", "sets", 1),
    ] {
        let dirs = four_dirs(sv, iv);
        for flags in [
            &[][..],
            &["--merge"],
            &["--decide"],
            &["--check-pairing"],
            &["--merge", "--decide"],
        ] {
            let mut results = Vec::new();
            for (name, d) in &dirs {
                let mut a: Vec<String> = strs(flags);
                a.push(d.join("spec.jsonl").to_str().unwrap().to_owned());
                a.push(d.join("impl.jsonl").to_str().unwrap().to_owned());
                let a: Vec<&str> = a.iter().map(String::as_str).collect();
                let (o, e, c) = conf_join(&a);
                results.push((name.clone(), masked(&o, d), masked(&e, d), c));
            }
            let (_, o0, e0, c0) = &results[0];
            let expect = if flags.contains(&"--check-pairing") {
                0
            } else {
                want
            };
            assert_eq!(
                *c0, expect,
                "{sv}/{iv} {flags:?}: plain/plain exit\n{o0}\n{e0}"
            );
            for (name, o, e, c) in &results[1..] {
                assert_eq!(
                    (c, o, e),
                    (c0, o0, e0),
                    "{sv}/{iv} {flags:?}: {name} differs from plain/plain"
                );
            }
        }
    }
}

// ----------------------------------------------------------------- item 3 --

#[test]
fn online_spec_gz_equals_plain() {
    for (sv, iv) in [("mixed", "mixed"), ("invis", "sets"), ("many", "many")] {
        let dirs = four_dirs(sv, iv);
        let mut results = Vec::new();
        for (name, d) in dirs.iter().take(2) {
            let (t, c) = cli(&[
                "online",
                "--spec",
                d.join("spec.jsonl").to_str().unwrap(),
                "--",
                iv,
            ]);
            results.push((name.clone(), masked(&t, d), c));
        }
        assert_eq!(results[0].1, results[1].1, "{sv}/{iv}: online text");
        assert_eq!(results[0].2, results[1].2, "{sv}/{iv}: online exit");
    }
}

// ----------------------------------------------------------------- item 4 --

#[test]
fn a_plain_file_named_gz_is_read_as_plain() {
    let d = scratch();
    let (sp, ip) = (d.join("spec.jsonl"), d.join("impl.jsonl"));
    assert_eq!(export_to(&sp, "spec", &[], "mixed").code, 0);
    assert_eq!(export_to(&ip, "impl", &[], "mixed").code, 0);
    let (sg, ig) = (d.join("plainspec.gz"), d.join("plainimpl.jsonl.gz"));
    std::fs::copy(&sp, &sg).unwrap();
    std::fs::copy(&ip, &ig).unwrap();
    for flags in [&[][..], &["--merge"], &["--check-pairing"], &["--decide"]] {
        let mut a = strs(flags);
        a.push(sg.to_str().unwrap().to_owned());
        a.push(ig.to_str().unwrap().to_owned());
        let (o, e, c) = conf_join(&a.iter().map(String::as_str).collect::<Vec<_>>());
        assert_eq!(c, 0, "{flags:?}: {o}{e}");
    }
    let (t, c) = cli(&["online", "--spec", sg.to_str().unwrap(), "--", "mixed"]);
    assert_eq!(c, 0, "{t}");
}

// ----------------------------------------------------------------- item 5 --

/// Damaged copies of a gzip summary: (label, bytes).
fn damaged(g: &[u8]) -> Vec<(String, Vec<u8>)> {
    let n = g.len();
    let mut v = Vec::new();
    for cut in [
        2usize,
        3,
        9,
        10,
        11,
        15,
        n / 3,
        n / 2,
        n - 9,
        n - 8,
        n - 5,
        n - 4,
        n - 1,
    ] {
        v.push((format!("truncated to {cut}/{n}"), g[..cut].to_vec()));
    }
    let mut c = g.to_vec();
    c[n / 2] ^= 0xff;
    v.push((format!("byte {} of the deflate stream flipped", n / 2), c));
    let mut c = g.to_vec();
    c[12] ^= 0x55;
    v.push(("byte 12 (deflate start) flipped".to_owned(), c));
    let mut c = g.to_vec();
    c[n - 8] ^= 0x01;
    v.push(("CRC-32 wrong".to_owned(), c));
    let mut c = g.to_vec();
    c[n - 4] ^= 0x01;
    v.push(("ISIZE wrong".to_owned(), c));
    v
}

#[test]
fn damaged_gzip_files_are_refused_everywhere() {
    let d = scratch();
    let (sp, ip) = (d.join("spec.jsonl"), d.join("impl.jsonl"));
    assert_eq!(export_to(&sp, "spec", &[], "many").code, 0);
    assert_eq!(export_to(&ip, "impl", &[], "many").code, 0);
    let (sg, ig) = (d.join("spec.jsonl.gz"), d.join("impl.jsonl.gz"));
    assert_eq!(export_to(&sg, "spec", &[], "many").code, 0);
    assert_eq!(export_to(&ig, "impl", &[], "many").code, 0);
    let mut failures = Vec::new();
    let mut messages = std::collections::BTreeSet::new();
    for (side, good) in [("spec", &sg), ("impl", &ig)] {
        let g = std::fs::read(good).unwrap();
        for (label, bytes) in damaged(&g) {
            let bad = d.join(format!("bad-{side}.jsonl.gz"));
            std::fs::write(&bad, &bytes).unwrap();
            // gzip itself must reject it, or the case is not a damaged file.
            assert!(zcat(&bad).is_none(), "{side} {label}: gzip -dc accepts it");
            let (s, i) = if side == "spec" {
                (&bad, &ip)
            } else {
                (&sp, &bad)
            };
            for flags in [
                &[][..],
                &["--merge"],
                &["--check-pairing"],
                &["--no-pairing-check"],
                &["--merge", "--no-pairing-check"],
                &["--decide"],
            ] {
                let mut a = strs(flags);
                a.push(s.to_str().unwrap().to_owned());
                a.push(i.to_str().unwrap().to_owned());
                let (o, e, c) = conf_join(&a.iter().map(String::as_str).collect::<Vec<_>>());
                let first = format!("{o}{e}")
                    .lines()
                    .find(|l| l.contains("gzip") || l.contains("refused") || l.contains("pairing"))
                    .unwrap_or("")
                    .to_owned();
                messages.insert(first.replace(d.to_str().unwrap(), "D"));
                if c != 2 {
                    failures.push(format!(
                        "conf-join {flags:?} {side} {label}: exit {c}: {}",
                        o.lines().next().unwrap_or("")
                    ));
                }
            }
            if side == "spec" {
                let (t, c) = cli(&["online", "--spec", bad.to_str().unwrap(), "--", "many"]);
                messages.insert(
                    t.lines()
                        .next()
                        .unwrap_or("")
                        .replace(d.to_str().unwrap(), "D"),
                );
                if c != 2 {
                    failures.push(format!(
                        "online --spec {label}: exit {c}: {}",
                        t.lines().next().unwrap_or("")
                    ));
                }
            }
        }
    }
    println!(
        "messages seen:\n{}",
        messages.iter().cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        failures.is_empty(),
        "accepted damaged input:\n{}",
        failures.join("\n")
    );
}

/// Trailing bytes after the gzip member (not a second member) are refused, exit 2: by the
/// default join, `--merge` and `--check-pairing`, on either side, and by online `--spec`.
#[test]
fn trailing_garbage_after_the_member_is_refused() {
    let d = scratch();
    let (sp, ip) = (d.join("spec.jsonl"), d.join("impl.jsonl"));
    let (sg, ig) = (d.join("spec.jsonl.gz"), d.join("impl.jsonl.gz"));
    assert_eq!(export_to(&sp, "spec", &[], "mixed").code, 0);
    assert_eq!(export_to(&ip, "impl", &[], "mixed").code, 0);
    assert_eq!(export_to(&sg, "spec", &[], "mixed").code, 0);
    assert_eq!(export_to(&ig, "impl", &[], "mixed").code, 0);
    for g in [&sg, &ig] {
        let mut b = std::fs::read(g).unwrap();
        b.extend_from_slice(b"garbage\n");
        std::fs::write(g, &b).unwrap();
    }
    let mut failures = Vec::new();
    for (side, s, i) in [("spec", &sg, &ip), ("impl", &sp, &ig)] {
        for flags in [&[][..], &["--merge"], &["--check-pairing"]] {
            let mut a = strs(flags);
            a.push(s.to_str().unwrap().to_owned());
            a.push(i.to_str().unwrap().to_owned());
            let (o, e, c) = conf_join(&a.iter().map(String::as_str).collect::<Vec<_>>());
            if c != 2 {
                failures.push(format!(
                    "conf-join {flags:?} {side}: exit {c}: {}{}",
                    o.lines().next().unwrap_or(""),
                    e.lines().next().unwrap_or("")
                ));
            }
        }
    }
    let (t, c) = cli(&["online", "--spec", sg.to_str().unwrap(), "--", "mixed"]);
    if c != 2 {
        failures.push(format!(
            "online --spec: exit {c}: {}",
            t.lines().next().unwrap_or("")
        ));
    }
    assert!(
        failures.is_empty(),
        "trailing garbage accepted:\n{}",
        failures.join("\n")
    );
}

/// Two concatenated members (as `cat a.gz b.gz` makes) are read as their concatenation.
#[test]
fn multi_member_gzip_is_read_whole() {
    let d = scratch();
    let (sp, ip) = (d.join("spec.jsonl"), d.join("impl.jsonl"));
    assert_eq!(export_to(&sp, "spec", &[], "many").code, 0);
    assert_eq!(export_to(&ip, "impl", &[], "many").code, 0);
    let text = std::fs::read(&sp).unwrap();
    let cut = text.len() / 2;
    let cut = cut + text[cut..].iter().position(|&b| b == b'\n').unwrap() + 1;
    let gz = |b: &[u8]| {
        use std::io::Write;
        let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::new(6));
        e.write_all(b).unwrap();
        e.finish().unwrap()
    };
    let mut m = gz(&text[..cut]);
    m.extend(gz(&text[cut..]));
    let sm = d.join("multi.gz");
    std::fs::write(&sm, &m).unwrap();
    let (o0, _, c0) = conf_join(&[sp.to_str().unwrap(), ip.to_str().unwrap()]);
    let (o1, _, c1) = conf_join(&[sm.to_str().unwrap(), ip.to_str().unwrap()]);
    assert_eq!(c1, c0);
    assert_eq!(
        masked(&o1.replace("multi.gz", "spec.jsonl"), &d),
        masked(&o0, &d)
    );
    let (o2, _, c2) = conf_join(&["--merge", sm.to_str().unwrap(), ip.to_str().unwrap()]);
    assert_eq!(c2, c0, "{o2}");
}

// ----------------------------------------------------------- graph store --

/// `export --graphs` with a `.gz` summary: the store stays plain and equals the plain run's.
#[test]
fn graph_store_stays_plain_beside_a_gz_summary() {
    let d = scratch();
    let (pp, ps) = (d.join("p.jsonl"), d.join("p.graphs.jsonl"));
    let (gp, gs) = (d.join("g.jsonl.gz"), d.join("g.graphs.jsonl"));
    let a = export_to(&pp, "spec", &["--graphs", ps.to_str().unwrap()], "mixed");
    let b = export_to(&gp, "spec", &["--graphs", gs.to_str().unwrap()], "mixed");
    assert_eq!((a.code, b.code), (0, 0), "{}\n{}", a.text, b.text);
    let (x, y) = (std::fs::read(&ps).unwrap(), std::fs::read(&gs).unwrap());
    assert_ne!(&y[..2], &[0x1f, 0x8b], "the store is plain");
    assert_eq!(
        gunzip(&std::fs::read(&gp).unwrap()),
        std::fs::read(&pp).unwrap()
    );
    // Same store but for names in it (the summary path, if recorded).
    let norm = |v: &[u8], n: &str| String::from_utf8_lossy(v).replace(n, "X");
    assert_eq!(norm(&y, "g.jsonl.gz"), norm(&x, "p.jsonl"));
}
