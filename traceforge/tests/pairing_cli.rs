//! conf-join's pairing check: `--check-pairing`, the check before every join, and
//! `--no-pairing-check`, on small hand-written summary files, one failing pair per contract row.
mod wg_common;

use std::path::{Path, PathBuf};
use std::process::Command;

use wg_common::*;

const HEAD: &str = concat!("{\"format\":1,\"minor\":1,\"tool\":\"traceforge\",\"program\":\"p\",\"size\":\"1\",",
    "\"visible\":[\"A\",\"B\"],\"roles\":[\"A\",\"B\"],\"model\":\"p2p\",\"enumeration\":\"complete\",\"encoding\":1}");

/// A line where A sends `a` and B receives `b` (B's receive after A's send).
fn line(a: &str, b: &str) -> String {
    format!("{{\"statuses\":{{\"A\":\"done\",\"B\":\"done\"}},\"words\":{{\"A\":[{{\"s\":{a}}}],\"B\":[{{\"r\":{b}}}]}},\"counts\":[0,1]}}")
}

fn write(dir: &Path, name: &str, head: &str, lines: &[String]) -> PathBuf {
    let p = dir.join(name);
    let mut t = format!("{head}\n");
    for l in lines { t.push_str(l); t.push('\n'); }
    std::fs::write(&p, t).unwrap();
    p
}

fn head_with(edit: &[(&str, &str)]) -> String {
    let mut h = HEAD.to_owned();
    for (old, new) in edit {
        assert_eq!(h.matches(old).count(), 1, "{old}");
        h = h.replacen(old, new, 1);
    }
    h
}

fn run(bin: &str, args: &[&str]) -> (String, String, i32) {
    let out = {
        let _r = spawn_guard();
        Command::new(bin).args(args).output().unwrap()
    };
    let r = (String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap(),
        out.status.code().unwrap_or(-1));
    println!("{bin} {args:?}: exit {}\n--- stdout\n{}--- stderr\n{}---", r.2, r.0, r.1);
    r
}

fn conf_join(args: &[&str]) -> (String, String, i32) {
    run(env!("CARGO_BIN_EXE_conf-join"), args)
}

/// One failing (or warning) pair: its files, the flags of the check, and the expected
/// `--check-pairing` stdout (paths written `{S}` and `{I}`) and exit code.
struct Case {
    name: &'static str,
    spec: (String, Vec<String>),
    imp: (String, Vec<String>),
    flags: Vec<&'static str>,
    expected: String,
    code: i32,
}

fn cases() -> Vec<Case> {
    let l1 = line("1", "1");
    let l2 = line("2", "2");
    let l3 = line("3", "3");
    let ok = |h: &str| (h.to_owned(), vec![l1.clone()]);
    vec![
        Case { name: "c2-unsorted-visible",
            spec: ok(&head_with(&[("\"visible\":[\"A\",\"B\"]", "\"visible\":[\"B\",\"A\"]")])), imp: ok(HEAD), flags: vec![],
            expected: concat!("pairing: C2: {S}: line 1: the `visible` list [\"B\", \"A\"] is not byte-sorted with distinct names\n",
                "pairing: C2: the two `visible` lists differ: [\"B\", \"A\"] and [\"A\", \"B\"]\n",
                "pairing: failed (2 checks)\n").into(), code: 2 },
        Case { name: "c2-unequal-roles",
            spec: ok(HEAD), imp: ok(&head_with(&[("\"roles\":[\"A\",\"B\"]", "\"roles\":[\"A\",\"B\",\"C\"]")])), flags: vec![],
            expected: concat!("pairing: C2: the two `roles` lists differ: [\"A\", \"B\"] and [\"A\", \"B\", \"C\"]\n",
                "pairing: failed (1 checks)\n").into(), code: 2 },
        Case { name: "c3-unequal-models",
            spec: ok(HEAD), imp: ok(&head_with(&[("\"model\":\"p2p\"", "\"model\":\"asyn\"")])), flags: vec![],
            expected: "pairing: C3: the two models differ: p2p and asyn\npairing: failed (1 checks)\n".into(), code: 2 },
        Case { name: "c3-cd-both",
            spec: ok(&head_with(&[("\"model\":\"p2p\"", "\"model\":\"cd\"")])),
            imp: ok(&head_with(&[("\"model\":\"p2p\"", "\"model\":\"cd\"")])), flags: vec![],
            expected: concat!("pairing: C3: the specification's model `cd` is not supported for a join (p2p or asyn)\n",
                "pairing: C3: the implementation's model `cd` is not supported for a join (p2p or asyn)\n",
                "pairing: failed (2 checks)\n").into(), code: 2 },
        Case { name: "c4-bounded-spec",
            spec: ok(&head_with(&[("\"enumeration\":\"complete\"", "\"enumeration\":\"bounded\"")])), imp: ok(HEAD), flags: vec![],
            expected: "pairing: C4: the specification is `bounded`, not `complete`\npairing: failed (1 checks)\n".into(), code: 2 },
        Case { name: "c6-repeated-line",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.clone(), l1.clone()]), flags: vec![],
            expected: "pairing: C6: {I}: line 3 repeats line 2\npairing: failed (1 checks)\n".into(), code: 2 },
        // A repeat of a line other than the previous one names the first line it repeats; so does
        // a second repeat (the first line is kept, not replaced by the repeat).
        Case { name: "c6-repeat-of-an-earlier-line",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.clone(), l2.clone(), l3.clone(), l1.clone(), l1.clone()]), flags: vec![],
            expected: concat!("pairing: C6: {I}: line 5 repeats line 2\npairing: C6: {I}: line 6 repeats line 2\n",
                "pairing: failed (2 checks)\n").into(), code: 2 },
        Case { name: "c6-unsorted-merge",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l2.clone(), l1.clone()]), flags: vec!["--merge"],
            expected: "pairing: C6: {I}: line 3 precedes line 2 in byte order (--merge needs sorted files)\npairing: failed (1 checks)\n".into(), code: 2 },
        Case { name: "c6-unsorted-plain",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l2.clone(), l1.clone()]), flags: vec![],
            expected: "pairing: ok\n".into(), code: 0 },
        Case { name: "c10-count-2-31",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,2147483648]")]), flags: vec![],
            expected: "pairing: C10: {I}: line 2: the count 2147483648 is out of bounds (both readers accept counts up to 2^31-1)\npairing: failed (1 checks)\n".into(), code: 2 },
        Case { name: "c10-count-2-31-minus-1",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,2147483647]")]), flags: vec![],
            expected: "pairing: ok\n".into(), code: 0 },
        Case { name: "c10-count-65536-decide",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,65536]")]), flags: vec!["--decide"],
            expected: concat!("pairing: warning: C10: {I}: line 2: the count 65536 exceeds 65535; ",
                "--decide refuses the join if it classifies this line\npairing: ok\n").into(), code: 0 },
        Case { name: "c10-count-65536-plain",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,65536]")]), flags: vec![],
            expected: "pairing: ok\n".into(), code: 0 },
        Case { name: "c10-count-65535-decide",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,65535]")]), flags: vec!["--decide"],
            expected: "pairing: ok\n".into(), code: 0 },
        // Above u64: the check leaves it to the join, which refuses the line as malformed.
        Case { name: "malformed-count-above-u64",
            spec: ok(HEAD), imp: (HEAD.into(), vec![l1.replace("\"counts\":[0,1]", "\"counts\":[0,18446744073709551616]")]), flags: vec![],
            expected: "pairing: ok\n".into(), code: 0 },
        // A header the join's reader refuses stops the check with the reader's own text
        // (`header_refusal`): nothing on stdout, the refusal on stderr, exit 2.
        Case { name: "malformed-roles-unsorted",
            spec: ok(&head_with(&[("\"roles\":[\"A\",\"B\"]", "\"roles\":[\"B\",\"A\"]")])), imp: ok(HEAD), flags: vec![],
            expected: String::new(), code: 2 },
        Case { name: "malformed-role-not-a-string",
            spec: ok(&head_with(&[("\"roles\":[\"A\",\"B\"]", "\"roles\":[\"A\",7]")])), imp: ok(HEAD), flags: vec![],
            expected: String::new(), code: 2 },
        Case { name: "c13-arity-mismatch",
            spec: (HEAD.into(), vec![line("{\"t\":\"Req\",\"f\":[1]}", "1")]),
            imp: (HEAD.into(), vec![line("{\"t\":\"Req\",\"f\":[1,2]}", "1")]), flags: vec![],
            expected: "pairing: C13: the tag \"Req\" has the field arities {1} in the specification and {2} in the implementation\npairing: failed (1 checks)\n".into(), code: 2 },
        Case { name: "c13-spec-only-tag",
            spec: (HEAD.into(), vec![line("{\"t\":\"Ping\",\"f\":[]}", "1")]), imp: ok(HEAD), flags: vec![],
            expected: concat!("pairing: warning: C13: the tag \"Ping\" (arities {0}) occurs only in the specification; ",
                "the implementation never sends it, which the join does not count against it\npairing: ok\n").into(), code: 0 },
        Case { name: "c13-impl-only-tag",
            spec: ok(HEAD), imp: (HEAD.into(), vec![line("1", "{\"t\":\"Pong\",\"f\":[1,2]}")]), flags: vec![],
            expected: concat!("pairing: warning: C13: the tag \"Pong\" (arities {2}) occurs only in the implementation; ",
                "the join reports the lines that carry it as uncovered\npairing: ok\n").into(), code: 0 },
        // C18 is a warning: a value tagged with an identity type's name, at any depth.
        Case { name: "c18-nested-thread-id",
            spec: (HEAD.into(), vec![line("{\"t\":\"Msg\",\"f\":[[{\"t\":\"ThreadId\",\"f\":[3]}]]}", "1")]),
            imp: (HEAD.into(), vec![line("{\"t\":\"Msg\",\"f\":[[{\"t\":\"ThreadId\",\"f\":[3]}]]}", "1"),
                line("{\"t\":\"Msg\",\"f\":[[{\"t\":\"Tid\",\"f\":[4]}]]}", "1")]), flags: vec![],
            expected: concat!("pairing: warning: C18: {S}: line 2: a value is tagged \"ThreadId\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n",
                "pairing: warning: C18: {I}: line 2: a value is tagged \"ThreadId\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n",
                "pairing: warning: C18: {I}: line 3: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n",
                "pairing: warning: C13: the tag \"Tid\" (arities {1}) occurs only in the implementation; the join reports the lines that carry it as uncovered\n",
                "pairing: ok\n").into(), code: 0 },
        // An ordinary tag `Tid` with one int field on both sides: a warning, and the join conforms.
        Case { name: "c18-canonical-tid",
            spec: (HEAD.into(), vec![line("{\"t\":\"Tid\",\"f\":[1]}", "1")]),
            imp: (HEAD.into(), vec![line("{\"t\":\"Tid\",\"f\":[1]}", "1")]), flags: vec![],
            expected: concat!("pairing: warning: C18: {S}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n",
                "pairing: warning: C18: {I}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n",
                "pairing: ok\n").into(), code: 0 },
        // The arity-mismatch pair with an unknown key on the implementation's line: the reader
        // refuses that line, so its tags feed neither C13 nor C18 and `Req` is spec-only.
        Case { name: "malformed-tagged-line",
            spec: (HEAD.into(), vec![line("{\"t\":\"Req\",\"f\":[1]}", "1")]),
            imp: (HEAD.into(), vec![line("{\"t\":\"Req\",\"f\":[1,2]}", "1").replacen("{", "{\"x\":0,", 1)]), flags: vec![],
            expected: concat!("pairing: warning: C13: the tag \"Req\" (arities {1}) occurs only in the specification; ",
                "the implementation never sends it, which the join does not count against it\npairing: ok\n").into(), code: 0 },
    ]
}

/// The case's files in a fresh directory: (spec, impl).
fn files(dir: &Path, c: &Case) -> (PathBuf, PathBuf) {
    (write(dir, &format!("{}-spec.jsonl", c.name), &c.spec.0, &c.spec.1),
     write(dir, &format!("{}-impl.jsonl", c.name), &c.imp.0, &c.imp.1))
}

fn expected(c: &Case, s: &Path, i: &Path) -> String {
    c.expected.replace("{S}", s.to_str().unwrap()).replace("{I}", i.to_str().unwrap())
}

/// The reader's refusal of a case's specification header, when it has one: the pairing check
/// stops with it, as the join would.
fn header_refusal(name: &str) -> Option<&'static str> {
    match name {
        "malformed-roles-unsorted" => Some("the header's `roles` list is not sorted and unique"),
        "malformed-role-not-a-string" => Some("a `roles` name is not a string"),
        _ => None,
    }
}

#[test]
fn check_pairing_prints_each_failed_row() {
    let dir = scratch();
    let mut bad = Vec::new();
    for c in cases() {
        let (s, i) = files(&dir, &c);
        let mut a: Vec<&str> = vec!["--check-pairing"];
        a.extend(c.flags.iter());
        a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
        let (o, e, code) = conf_join(&a);
        let want = expected(&c, &s, &i);
        let want_err = header_refusal(c.name)
            .map(|r| format!("conf-join: refused: {}: line 1: {r}\n", s.display()))
            .unwrap_or_default();
        if (o.as_str(), e.as_str(), code) != (want.as_str(), want_err.as_str(), c.code) {
            bad.push(format!("{}: exit {code}\n{o}{e}--- want exit {}\n{want}{want_err}", c.name, c.code));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The block printed for a refused join, with every value masked.
fn shape(block: &str) -> Vec<String> {
    block.lines().map(|l| l.split_once(':').map_or(l.to_owned(), |(k, _)| k.to_owned())).collect()
}

#[test]
fn a_failing_pair_refuses_the_join() {
    let dir = scratch();
    // The refused block's shape, from a join refused for another reason (a missing file).
    let (refused_block, _, _) = conf_join(&[dir.join("none.jsonl").to_str().unwrap(), dir.join("none.jsonl").to_str().unwrap()]);
    let mut bad = Vec::new();
    for c in cases().into_iter().filter(|c| c.code == 2 && header_refusal(c.name).is_none()) {
        let (s, i) = files(&dir, &c);
        // The join itself gets the same flags (--decide, --merge) as the check.
        let mut a: Vec<&str> = c.flags.clone();
        a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
        let (o, e, code) = conf_join(&a);
        let want = expected(&c, &s, &i);
        let rows: Vec<&str> = want.lines().filter(|l| !l.starts_with("pairing: failed")).collect();
        let n = rows.iter().filter(|l| !l.starts_with("pairing: warning:")).count();
        let mut want_err: String = rows.iter().filter(|l| !l.starts_with("pairing: warning:"))
            .map(|l| format!("conf-join: {l}\n")).collect();
        want_err.push_str(&format!("conf-join: refused: the pairing check failed ({n} checks; --no-pairing-check skips it)\n"));
        if code != 2 || e != want_err || shape(&o) != shape(&refused_block) || !o.starts_with("--- measurements") {
            bad.push(format!("{}: exit {code}\n--- stderr\n{e}--- want\n{want_err}--- stdout\n{o}", c.name));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn warnings_go_to_stderr_and_the_join_runs() {
    let dir = scratch();
    let mut seen = 0;
    for c in cases().into_iter().filter(|c| c.code == 0 && c.expected.contains("pairing: warning:")) {
        seen += 1;
        let (s, i) = files(&dir, &c);
        let mut a: Vec<&str> = c.flags.clone();
        a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
        let (o, e, code) = conf_join(&a);
        // The check before a join does not take --decide: its C10 warning is --check-pairing's only.
        let warn: String = expected(&c, &s, &i).lines()
            .filter(|l| l.starts_with("pairing: warning:") && !l.starts_with("pairing: warning: C10:"))
            .map(|l| format!("conf-join: {l}\n")).collect();
        let mut n = vec!["--no-pairing-check"];
        n.extend(a.iter());
        let (o2, e2, code2) = conf_join(&n);
        // The warnings, then whatever the join itself prints, as before.
        assert_eq!(e, format!("{warn}{e2}"), "{}", c.name);
        assert_eq!((code, untimed(&o)), (code2, untimed(&o2)), "{}: the join's output", c.name);
        if c.name.starts_with("c13-") || c.name.starts_with("c18-") {
            assert_eq!(e2, "", "{}", c.name);
            assert!(o.contains("verdict:"), "{}: the join ran: {o}", c.name);
        }
        if c.name == "c18-canonical-tid" {
            assert!(o.contains("verdict: conforms\n") && code == 0, "{}: conforms: {o}", c.name);
        }
    }
    assert_eq!(seen, 6, "C13 spec-only, C13 impl-only, C10 --decide, two C18, the malformed tagged line");
}

/// Malformed input passes the check and the join refuses it with its own message, as before.
#[test]
fn malformed_input_is_left_to_the_join() {
    let dir = scratch();
    let mut seen = 0;
    for c in cases().into_iter().filter(|c| c.name.starts_with("malformed-")) {
        seen += 1;
        let (s, i) = files(&dir, &c);
        let (ss, is) = (s.to_str().unwrap(), i.to_str().unwrap());
        let want = if c.name == "malformed-role-not-a-string" {
            format!("conf-join: refused: {ss}: line 1: a `roles` name is not a string\n")
        } else if c.name == "malformed-tagged-line" {
            // The implicit check's C13 warning, then the reader's refusal.
            format!(concat!("conf-join: pairing: warning: C13: the tag \"Req\" (arities {{1}}) occurs only in the ",
                "specification; the implementation never sends it, which the join does not count against it\n",
                "conf-join: refused: {}: line 2: unknown key `x`\n"), is)
        } else if c.name == "malformed-roles-unsorted" {
            format!("conf-join: refused: {ss}: line 1: the header's `roles` list is not sorted and unique\n")
        } else {
            format!("conf-join: refused: {is}: line 2: a count is not a non-negative integer\n")
        };
        for flags in [vec![], vec!["--merge"], vec!["--decide"]] {
            let mut a: Vec<&str> = flags.clone();
            a.extend([ss, is]);
            let (o, e, code) = conf_join(&a);
            assert_eq!((code, e.as_str()), (2, want.as_str()), "{} {flags:?}", c.name);
            let mut n = vec!["--no-pairing-check"];
            n.extend(a.iter());
            let (o2, e2, code2) = conf_join(&n);
            if c.name == "malformed-tagged-line" {
                let warn = want.lines().next().unwrap();
                assert_eq!((code, e.strip_prefix(&format!("{warn}\n")).unwrap(), untimed(&o)),
                    (code2, e2.as_str(), untimed(&o2)), "{} {flags:?}", c.name);
            } else {
                assert_eq!((code, e, untimed(&o)), (code2, e2, untimed(&o2)), "{} {flags:?}", c.name);
            }
        }
    }
    assert_eq!(seen, 4);
}

fn untimed(t: &str) -> String {
    t.lines().map(|l| match l.split_once(": ") {
        Some((k, _)) if k.ends_with("_ms") || k == "peak_rss_kb" => format!("{k}: <masked>"),
        _ => match l.find(" decide_ms=") { Some(i) => format!("{} decide_ms=<masked>", &l[..i]), None => l.to_owned() },
    }).collect::<Vec<_>>().join("\n")
}

/// `--no-pairing-check` gives what the join gave before the check existed: the reference build's
/// conf-join is `WG_BASE_CONF_JOIN`. Ignored; run with that variable set.
#[test]
#[ignore]
fn no_pairing_check_is_the_previous_join() {
    let base = std::env::var("WG_BASE_CONF_JOIN").expect("WG_BASE_CONF_JOIN");
    let dir = scratch();
    let mut bad = Vec::new();
    for c in cases() {
        let (s, i) = files(&dir, &c);
        let mut a: Vec<&str> = c.flags.clone();
        a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
        let (bo, be, bc) = run(&base, &a);
        let mut n = vec!["--no-pairing-check"];
        n.extend(a.iter());
        let (no, ne, nc) = conf_join(&n);
        if (bc, untimed(&bo), be.clone()) != (nc, untimed(&no), ne.clone()) {
            bad.push(format!("{}: base exit {bc} vs {nc}\n{be}{ne}", c.name));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// A JMC golden file (minor 0, no `roles`) joined with itself.
const JMC_GOLDEN: &str = concat!(
    "{\"format\":1,\"tool\":\"jmc\",\"program\":\"a2-pb-k2q1\",\"size\":\"k2q1\",\"visible\":[\"c0\",\"c1\"],\"model\":\"p2p\",\"enumeration\":\"complete\",\"encoding\":1}\n",
    "{\"statuses\":{\"c0\":\"done\",\"c1\":\"done\"},\"words\":{\"c0\":[{\"s\":{\"t\":\"Put\",\"f\":[0,0,0]}},{\"r\":{\"t\":\"Ack\",\"f\":[]}}],\"c1\":[{\"s\":{\"t\":\"Get\",\"f\":[1,0]}},{\"r\":{\"t\":\"Val\",\"f\":[0]}}]},\"counts\":[0,0,0,1],\"n\":1}\n",
    "{\"statuses\":{\"c0\":\"done\",\"c1\":\"done\"},\"words\":{\"c0\":[{\"s\":{\"t\":\"Put\",\"f\":[0,0,0]}},{\"r\":{\"t\":\"Ack\",\"f\":[]}}],\"c1\":[{\"s\":{\"t\":\"Get\",\"f\":[1,0]}},{\"r\":{\"t\":\"None\",\"f\":[]}}]},\"counts\":[0,1,0,0],\"n\":1}\n");

#[test]
fn passing_pairs_check_ok_and_join_as_before() {
    let dir = scratch();
    let g = dir.join("golden.jsonl");
    std::fs::write(&g, JMC_GOLDEN).unwrap();
    let gs = g.to_str().unwrap();
    // The golden file is in exploration order, not byte order: its third line
    // ("None") sorts before its second ("Val"), so --merge needs a sorted copy.
    let mut lines: Vec<&str> = JMC_GOLDEN.lines().collect();
    let head = lines.remove(0);
    lines.sort();
    let sorted = dir.join("golden-sorted.jsonl");
    std::fs::write(&sorted, format!("{head}\n{}\n", lines.join("\n"))).unwrap();
    let ss = sorted.to_str().unwrap();
    let unsorted = format!("pairing: C6: {gs}: line 3 precedes line 2 in byte order (--merge needs sorted files)\n");
    assert_eq!(
        conf_join(&["--check-pairing", "--merge", gs, gs]),
        (format!("{unsorted}{unsorted}pairing: failed (2 checks)\n"), String::new(), 2)
    );
    for flags in [vec![], vec!["--merge"], vec!["--decide"], vec!["--merge", "--decide"]] {
        let gs = if flags.contains(&"--merge") { ss } else { gs };
        let mut a = vec!["--check-pairing"];
        a.extend(flags.iter());
        a.extend([gs, gs]);
        assert_eq!(conf_join(&a), ("pairing: ok\n".to_owned(), String::new(), 0), "{flags:?}");
        let mut j = flags.clone();
        j.extend([gs, gs]);
        let (o, e, c) = conf_join(&j);
        let mut n = vec!["--no-pairing-check"];
        n.extend(j.iter());
        let (o2, e2, c2) = conf_join(&n);
        assert_eq!((c, e.as_str(), untimed(&o)), (c2, e2.as_str(), untimed(&o2)), "{flags:?}");
        // The join's own stderr (here its minor-0 roles warning) is as before.
        assert_eq!(c, 0, "{o}");
        // P5 amendment 1, Part B: `--merge` adds its statistics line after the warning.
        let mut want = "warning: roles were not compared (minor-0 header)\n".to_owned();
        if flags.contains(&"--merge") {
            let note = e
                .lines()
                .find(|l| l.starts_with("conf-join: merge: spec_groups="))
                .unwrap_or("(missing)");
            want.push_str(&format!("{note}\n"));
        }
        assert_eq!(e, want, "{e}");
        assert!(!o.contains("\nmerge: "), "{o}");
    }
}

#[test]
fn check_pairing_refusals() {
    let dir = scratch();
    let ok = write(&dir, "ok.jsonl", HEAD, &[line("1", "1")]);
    let oks = ok.to_str().unwrap();
    // Combined with any other option: exit 2.
    for extra in [vec!["--no-pairing-check"], vec!["--witness-dir", "w"], vec!["--decide-budget", "5"]] {
        let mut a = vec!["--check-pairing"];
        a.extend(extra.iter());
        a.extend([oks, oks]);
        let (o, e, c) = conf_join(&a);
        assert_eq!((c, o.as_str()), (2, ""), "{extra:?}");
        assert_eq!(e, "conf-join: --check-pairing takes only --merge and --decide\n", "{extra:?}");
    }
    assert!(!Path::new("w").exists());
    // Unreadable or empty files, a header or a line that is not a JSON object: refused, exit 2.
    let empty = dir.join("empty.jsonl");
    std::fs::write(&empty, "").unwrap();
    let arr = write(&dir, "arr.jsonl", "[1]", &[]);
    let badline = write(&dir, "badline.jsonl", HEAD, &["7".to_owned()]);
    let notjson = write(&dir, "notjson.jsonl", HEAD, &["{".to_owned()]);
    for (f, what) in [(dir.join("missing.jsonl"), ""), (empty, "the file is empty"), (arr, "line 1: the header is not a JSON object"),
                      (badline, "line 2: the line is not a JSON object"), (notjson, "line 2: not JSON")] {
        let (o, e, c) = conf_join(&["--check-pairing", f.to_str().unwrap(), oks]);
        assert_eq!((c, o.as_str()), (2, ""), "{}", f.display());
        assert!(e.starts_with(&format!("conf-join: refused: {}: {what}", f.display())), "{e}");
        // The join is refused the same way, before it runs.
        let (o, e2, c) = conf_join(&[f.to_str().unwrap(), oks]);
        assert_eq!(c, 2);
        assert!(e2.starts_with(&format!("conf-join: refused: {}: {what}", f.display())), "{e2}");
        assert!(o.starts_with("--- measurements"), "{o}");
    }
    // A JSON line that is not a summary is left to the join.
    let odd = write(&dir, "odd.jsonl", HEAD, &["{\"x\":1}".to_owned()]);
    assert_eq!(conf_join(&["--check-pairing", odd.to_str().unwrap(), oks]).0, "pairing: ok\n");
}

/// A header the join's reader refuses, on either side, with tagged lines on both: the pairing
/// check stops at once with the reader's refusal, so the join and `--check-pairing` print that
/// one line and no warning, exit 2, and the text is the join's own (`--no-pairing-check`).
#[test]
fn a_refused_header_stops_the_check_with_the_readers_text() {
    let dir = scratch();
    let bad = head_with(&[("\"encoding\":1", "\"x\":1,\"encoding\":1")]);
    let tagged = vec![line("{\"t\":\"Req\",\"f\":[1]}", "{\"t\":\"Ack\",\"f\":[]}")];
    let other = vec![line("{\"t\":\"Ping\",\"f\":[2]}", "1")];
    for bad_side in ["spec", "impl"] {
        let (sh, ih) = if bad_side == "spec" { (bad.as_str(), HEAD) } else { (HEAD, bad.as_str()) };
        let s = write(&dir, &format!("{bad_side}-s.jsonl"), sh, &tagged);
        let i = write(&dir, &format!("{bad_side}-i.jsonl"), ih, &other);
        let (ss, is) = (s.to_str().unwrap(), i.to_str().unwrap());
        let refused = if bad_side == "spec" { ss } else { is };
        let want = format!("conf-join: refused: {refused}: line 1: unknown header key `x` (neither writer emits it)\n");
        for flags in [vec![], vec!["--merge"]] {
            let mut a: Vec<&str> = flags.clone();
            a.extend([ss, is]);
            let (_, e, code) = conf_join(&a);
            assert_eq!((code, e.as_str()), (2, want.as_str()), "{bad_side} {flags:?}: the join");
            let mut n = vec!["--no-pairing-check"];
            n.extend(a.iter());
            let (_, e2, code2) = conf_join(&n);
            assert_eq!((code2, e2.as_str()), (2, want.as_str()), "{bad_side} {flags:?}: the join's own refusal");
            let mut c = vec!["--check-pairing"];
            c.extend(a.iter());
            let (o3, e3, code3) = conf_join(&c);
            assert_eq!((code3, o3.as_str(), e3.as_str()), (2, "", want.as_str()), "{bad_side} {flags:?}: --check-pairing");
        }
    }
}

/// Added by the tester (feat/cj-mem, gate cjmem-01, optional). The order of the refusals with
/// `--witness-dir` naming a non-empty directory, now that the check's reading is handed to the
/// join (`CJ-MEM` (a)): a pair with a warning prints the warning, then the witness directory's
/// refusal (the check's reading is not used); a failing pair is refused by the check, the
/// directory unmentioned; a pair whose line the reader refuses (no reading kept) is refused for
/// the directory, before the reader. Each against `--no-pairing-check`, with and without --decide.
#[test]
fn cjm_witness_dir_refusal_comes_after_the_check() {
    let dir = scratch();
    let wd = dir.join("witness");
    std::fs::create_dir_all(&wd).unwrap();
    std::fs::write(wd.join("occupied"), "x").unwrap();
    let wds = wd.to_str().unwrap();
    let all = cases();
    let by = |n: &str| all.iter().find(|c| c.name == n).unwrap_or_else(|| panic!("{n}"));
    for flags in [vec![], vec!["--decide"]] {
        for name in ["c13-spec-only-tag", "c6-repeated-line", "malformed-tagged-line"] {
            let c = by(name);
            let (s, i) = files(&dir, c);
            let mut a: Vec<&str> = flags.clone();
            a.extend(["--witness-dir", wds, s.to_str().unwrap(), i.to_str().unwrap()]);
            let (o, e, code) = conf_join(&a);
            let mut n = vec!["--no-pairing-check"];
            n.extend(a.iter());
            let (o2, e2, code2) = conf_join(&n);
            assert_eq!((code, code2), (2, 2), "{name} {flags:?}");
            assert!(e2.starts_with("conf-join: refused: ") && e2.contains("the witness directory is not empty"),
                "{name} {flags:?}: {e2}");
            assert_eq!(e2.lines().count(), 1, "{name} {flags:?}: {e2}");
            assert_eq!(shape(&o), shape(&o2), "{name} {flags:?}: the refused block");
            match name {
                "c6-repeated-line" => assert_eq!(e, format!(concat!(
                    "conf-join: pairing: C6: {}: line 3 repeats line 2\n",
                    "conf-join: refused: the pairing check failed (1 checks; --no-pairing-check skips it)\n"),
                    i.display()), "{name} {flags:?}"),
                _ => {
                    let warn: String = e.lines().filter(|l| l.starts_with("conf-join: pairing: warning: "))
                        .map(|l| format!("{l}\n")).collect();
                    assert_eq!(warn.lines().count(), 1, "{name} {flags:?}: {e}");
                    assert_eq!(e, format!("{warn}{e2}"), "{name} {flags:?}");
                }
            }
        }
    }
    // The directory was not touched.
    assert_eq!(std::fs::read_dir(&wd).unwrap().count(), 1);
}

// ------------------------------------------------------------------ C13u --
// Added by the tester (feat/c13u). C13u (SPEC.md §4 "Encoded names", §6.3, §7.2): a tag written
// in one file with arity 0 and with a positive arity is a warning per file, specification first,
// after both files are read and before the two-sided rows; a C13 failure whose sets differ gets
// the C13u suffix when either set is mixed. Expected texts are written from §7.2's wording.

/// §7.2's C13u warning row, as `--check-pairing` prints it.
fn c13u_warning(tag: &str, arities: &str, side: &str) -> String {
    format!("pairing: warning: C13u: the tag {tag} has the field arities {arities} in the {side}: one encoded name \
             is written both with and without fields, which §4 forbids; rename one of the elements\n")
}

/// §7.2's C13 failure row, with the C13u suffix when `mixed` names a side.
fn c13_failure(tag: &str, s: &str, i: &str, mixed: Option<&str>) -> String {
    let suffix = mixed.map(|m| format!("; {tag} is used with and without fields in the {m} (C13u)")).unwrap_or_default();
    format!("pairing: C13: the tag {tag} has the field arities {s} in the specification and {i} in the implementation{suffix}\n")
}

/// A tagged value: `{"t":T,"f":[fields]}`.
fn tv(t: &str, fields: &[&str]) -> String {
    format!("{{\"t\":{},\"f\":[{}]}}", serde_json::to_string(t).unwrap(), fields.join(","))
}

/// One C13u case: the two files' lines (under `HEAD`), the expected `--check-pairing` stdout and
/// exit code.
struct UCase {
    name: &'static str,
    spec: Vec<String>,
    imp: Vec<String>,
    expected: String,
    code: i32,
}

fn c13u_cases() -> Vec<UCase> {
    let q = |t: &str| serde_json::to_string(t).unwrap();
    // `Canceled` as a one-field message and as a unit value inside another message (A2A's shape).
    let msg = tv("Canceled", &["\"t1\""]);
    let unit_in = tv("CancelOk", &["2", &tv("Canceled", &[])]);
    let mixed_line = line(&msg, &unit_in);
    let only_msg = line(&msg, "1");
    let ok_tail = "pairing: ok\n";
    vec![
        // Mixed on both sides, equal sets: two warnings, specification first; C13 passes. The
        // two arities come from two different lines of each file (the set is the file's).
        UCase { name: "both-mixed-equal",
            spec: vec![line(&msg, "1"), line("1", &unit_in)],
            imp: vec![mixed_line.clone()],
            expected: [c13u_warning(&q("Canceled"), "{0, 1}", "specification"),
                c13u_warning(&q("Canceled"), "{0, 1}", "implementation"), ok_tail.into()].concat(),
            code: 0 },
        // Mixed in the specification only, the tag absent from the implementation: the C13u
        // warning names the specification, then C13's one-sided warning (a two-sided row) after it.
        UCase { name: "spec-mixed-spec-only",
            spec: vec![mixed_line.clone()], imp: vec![line("1", "1")],
            expected: [c13u_warning(&q("Canceled"), "{0, 1}", "specification"),
                format!("pairing: warning: C13: the tag \"CancelOk\" (arities {{2}}) occurs only in the specification; the implementation never sends it, which the join does not count against it\n"),
                format!("pairing: warning: C13: the tag \"Canceled\" (arities {{0, 1}}) occurs only in the specification; the implementation never sends it, which the join does not count against it\n"),
                ok_tail.into()].concat(),
            code: 0 },
        UCase { name: "impl-mixed-impl-only",
            spec: vec![line("1", "1")], imp: vec![mixed_line.clone()],
            expected: [c13u_warning(&q("Canceled"), "{0, 1}", "implementation"),
                format!("pairing: warning: C13: the tag \"CancelOk\" (arities {{2}}) occurs only in the implementation; the join reports the lines that carry it as uncovered\n"),
                format!("pairing: warning: C13: the tag \"Canceled\" (arities {{0, 1}}) occurs only in the implementation; the join reports the lines that carry it as uncovered\n"),
                ok_tail.into()].concat(),
            code: 0 },
        // Unequal sets, the specification's mixed: the C13 failure with the suffix naming it, and
        // the specification's C13u warning (failures print before warnings).
        UCase { name: "spec-mixed-unequal",
            spec: vec![mixed_line.clone()], imp: vec![line(&msg, &tv("CancelOk", &["2", "3"]))],
            expected: [c13_failure(&q("Canceled"), "{0, 1}", "{1}", Some("specification")),
                c13u_warning(&q("Canceled"), "{0, 1}", "specification"), "pairing: failed (1 checks)\n".into()].concat(),
            code: 2 },
        UCase { name: "impl-mixed-unequal",
            spec: vec![line("1", &unit_in)], imp: vec![mixed_line.clone()],
            expected: [c13_failure(&q("Canceled"), "{0}", "{0, 1}", Some("implementation")),
                c13u_warning(&q("Canceled"), "{0, 1}", "implementation"), "pairing: failed (1 checks)\n".into()].concat(),
            code: 2 },
        UCase { name: "both-mixed-unequal",
            spec: vec![mixed_line.clone()],
            imp: vec![line(&tv("Canceled", &["\"t1\"", "\"t2\""]), &unit_in)],
            expected: [c13_failure(&q("Canceled"), "{0, 1}", "{0, 2}", Some("specification and the implementation")),
                c13u_warning(&q("Canceled"), "{0, 1}", "specification"),
                c13u_warning(&q("Canceled"), "{0, 2}", "implementation"), "pairing: failed (1 checks)\n".into()].concat(),
            code: 2 },
        // {0} against {1}: neither set holds 0 with a positive arity, so no suffix and no warning.
        UCase { name: "unit-against-fields-no-suffix",
            spec: vec![line("1", &unit_in)], imp: vec![line(&msg, &tv("CancelOk", &["2", "3"]))],
            expected: c13_failure(&q("Canceled"), "{0}", "{1}", None) + "pairing: failed (1 checks)\n",
            code: 2 },
        // A value nested inside a message's field, in a list, at depth 3: the arity set {0, 1, 2}
        // of `X` (S is the full set), on both sides, so C13 passes.
        UCase { name: "nested-three-arities",
            spec: vec![line(&tv("Msg", &[&format!("[{},{}]", tv("X", &[]), tv("W", &[&tv("X", &["1", "2"])]))]),
                &tv("Box", &[&tv("X", &["7"])]))],
            imp: vec![line(&tv("Msg", &[&format!("[{},{}]", tv("X", &[]), tv("W", &[&tv("X", &["1", "2"])]))]),
                &tv("Box", &[&tv("X", &["7"])]))],
            expected: [c13u_warning(&q("X"), "{0, 1, 2}", "specification"),
                c13u_warning(&q("X"), "{0, 1, 2}", "implementation"), ok_tail.into()].concat(),
            code: 0 },
        // Two mixed tags in one file: one warning each (here in the tags' byte order; §7.2 does
        // not fix the order among tags). An escaped tag name is printed as a JSON string.
        UCase { name: "two-mixed-tags-escaped",
            spec: vec![line(&tv("b\"q", &[&tv("b\"q", &[])]), &tv("A", &[&tv("A", &[])]))],
            imp: vec![line(&tv("b\"q", &[&tv("b\"q", &[])]), &tv("A", &[&tv("A", &[])]))],
            expected: [c13u_warning(&q("A"), "{0, 1}", "specification"), c13u_warning(&q("b\"q"), "{0, 1}", "specification"),
                c13u_warning(&q("A"), "{0, 1}", "implementation"), c13u_warning(&q("b\"q"), "{0, 1}", "implementation"),
                ok_tail.into()].concat(),
            code: 0 },
        // The order with the other warnings: C18 (while reading, specification then
        // implementation), then C13u per file, then C13's one-sided warnings. (`Zed` sorts after `Tid`: line 2 is the
        // `Tid` line in both files.)
        UCase { name: "order-with-c18-and-c13",
            spec: vec![line(&tv("Tid", &["1"]), &tv("Ok", &[&tv("Tid", &[])]))],
            imp: vec![line(&tv("Tid", &["1"]), &tv("Ok", &[&tv("Tid", &[])])), line(&tv("Zed", &["1"]), "1")],
            expected: [
                "pairing: warning: C18: {S}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n".to_owned(),
                "pairing: warning: C18: {S}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n".to_owned(),
                "pairing: warning: C18: {I}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n".to_owned(),
                "pairing: warning: C18: {I}: line 2: a value is tagged \"Tid\", the name of an identity type; if it is a process identity, the programs must send its role name instead\n".to_owned(),
                c13u_warning(&q("Tid"), "{0, 1}", "specification"), c13u_warning(&q("Tid"), "{0, 1}", "implementation"),
                "pairing: warning: C13: the tag \"Zed\" (arities {1}) occurs only in the implementation; the join reports the lines that carry it as uncovered\n".to_owned(),
                ok_tail.into()].concat(),
            code: 0 },
        // Clean files. Only positive arities {1, 2}: no C13u.
        UCase { name: "positive-only",
            spec: vec![line(&tv("Req", &["1"]), &tv("Req", &["1", "2"]))],
            imp: vec![line(&tv("Req", &["1"]), &tv("Req", &["1", "2"]))],
            expected: ok_tail.into(), code: 0 },
        // Only arity 0, as a message and nested: no C13u.
        UCase { name: "zero-only",
            spec: vec![line(&tv("Ping", &[]), &tv("Ok", &[&tv("Ping", &[])]))],
            imp: vec![line(&tv("Ping", &[]), &tv("Ok", &[&tv("Ping", &[])]))],
            expected: ok_tail.into(), code: 0 },
        // An optional's two encoded names, `None` (no fields) and `Some` (one): distinct names.
        UCase { name: "none-and-some",
            spec: vec![line(&tv("None", &[]), &tv("Some", &["1"]))],
            imp: vec![line(&tv("None", &[]), &tv("Some", &["1"]))],
            expected: ok_tail.into(), code: 0 },
        // The mixed tag only in a line the reader refuses (an unknown key): it contributes
        // nothing, so no C13u, and `Canceled`'s tags are not one-sided warnings either.
        UCase { name: "mixed-only-in-refused-line",
            spec: vec![line("1", "1"), mixed_line.replacen('{', "{\"x\":0,", 1)],
            imp: vec![line("1", "1")],
            expected: ok_tail.into(), code: 0 },
        // Arity 0 in an accepted line, the positive arity only in a refused one: the file's set is
        // {0}, so no C13u; the implementation also has {0}, so C13 passes.
        UCase { name: "mixed-across-a-refused-line",
            spec: vec![line("1", &unit_in), only_msg.replacen('{', "{\"x\":0,", 1)],
            imp: vec![line("1", &unit_in)],
            expected: ok_tail.into(), code: 0 },
    ]
}

/// The case's files, each line list in byte order (so `--merge` sees sorted files).
fn ucase_files(dir: &Path, c: &UCase) -> (PathBuf, PathBuf) {
    let sorted = |ls: &[String]| { let mut v = ls.to_vec(); v.sort(); v };
    (write(dir, &format!("c13u-{}-spec.jsonl", c.name), HEAD, &sorted(&c.spec)),
     write(dir, &format!("c13u-{}-impl.jsonl", c.name), HEAD, &sorted(&c.imp)))
}

fn ucase_expected(c: &UCase, s: &Path, i: &Path) -> String {
    c.expected.replace("{S}", s.to_str().unwrap()).replace("{I}", i.to_str().unwrap())
}

/// `--check-pairing` on each C13u case (also under --merge and --decide: C13u does not depend on
/// either), stdout exactly, stderr empty.
#[test]
fn c13u_check_pairing_rows() {
    let dir = scratch();
    let mut bad = Vec::new();
    for c in c13u_cases() {
        let (s, i) = ucase_files(&dir, &c);
        let want = ucase_expected(&c, &s, &i);
        for flags in [vec![], vec!["--merge"], vec!["--decide"]] {
            let mut a: Vec<&str> = vec!["--check-pairing"];
            a.extend(flags.iter());
            a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
            let (o, e, code) = conf_join(&a);
            if (o.as_str(), e.as_str(), code) != (want.as_str(), "", c.code) {
                bad.push(format!("{} {flags:?}: exit {code}\n{o}{e}--- want exit {}\n{want}", c.name, c.code));
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The check before a join: a passing case prints its warnings (C13u included) on stderr with
/// conf-join's prefix, then the join runs as with `--no-pairing-check`; a failing case prints
/// only its failures (with the C13u suffix) and refuses the join, no warning.
#[test]
fn c13u_before_the_join() {
    let dir = scratch();
    let mut bad = Vec::new();
    for c in c13u_cases() {
        let (s, i) = ucase_files(&dir, &c);
        let want = ucase_expected(&c, &s, &i);
        for flags in [vec![], vec!["--merge"]] {
            let mut a: Vec<&str> = flags.clone();
            a.extend([s.to_str().unwrap(), i.to_str().unwrap()]);
            let (o, e, code) = conf_join(&a);
            let mut n = vec!["--no-pairing-check"];
            n.extend(a.iter());
            let (o2, e2, code2) = conf_join(&n);
            let ok = if c.code == 0 {
                let warn: String = want.lines().filter(|l| l.starts_with("pairing: warning:"))
                    .map(|l| format!("conf-join: {l}\n")).collect();
                (code, e.clone(), untimed(&o)) == (code2, format!("{warn}{e2}"), untimed(&o2))
            } else {
                let rows: Vec<&str> = want.lines()
                    .filter(|l| !l.starts_with("pairing: warning:") && !l.starts_with("pairing: failed")).collect();
                let mut we: String = rows.iter().map(|l| format!("conf-join: {l}\n")).collect();
                we.push_str(&format!("conf-join: refused: the pairing check failed ({} checks; --no-pairing-check skips it)\n", rows.len()));
                code == 2 && e == we && o.starts_with("--- measurements")
            };
            if !ok {
                bad.push(format!("{} {flags:?}: exit {code}\n--- stderr\n{e}--- no-check exit {code2}\n{e2}--- want\n{want}", c.name));
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// A header the reader refuses, on either side, with mixed tags in both files: the check stops
/// with the reader's refusal only, no C13u warning, in `--check-pairing` and before the join.
#[test]
fn c13u_a_refused_header_gives_no_warning() {
    let dir = scratch();
    let bad = head_with(&[("\"encoding\":1", "\"x\":1,\"encoding\":1")]);
    let mixed = vec![line(&tv("Canceled", &["\"t1\""]), &tv("CancelOk", &["2", &tv("Canceled", &[])]))];
    for bad_side in ["spec", "impl"] {
        let (sh, ih) = if bad_side == "spec" { (bad.as_str(), HEAD) } else { (HEAD, bad.as_str()) };
        let s = write(&dir, &format!("c13u-h-{bad_side}-s.jsonl"), sh, &mixed);
        let i = write(&dir, &format!("c13u-h-{bad_side}-i.jsonl"), ih, &mixed);
        let (ss, is) = (s.to_str().unwrap(), i.to_str().unwrap());
        let refused = if bad_side == "spec" { ss } else { is };
        let want = format!("conf-join: refused: {refused}: line 1: unknown header key `x` (neither writer emits it)\n");
        assert_eq!(conf_join(&["--check-pairing", ss, is]), (String::new(), want.clone(), 2), "{bad_side}: --check-pairing");
        for flags in [vec![], vec!["--merge"]] {
            let mut a: Vec<&str> = flags.clone();
            a.extend([ss, is]);
            let (_, e, code) = conf_join(&a);
            assert_eq!((code, e.as_str()), (2, want.as_str()), "{bad_side} {flags:?}: the join");
        }
    }
}

/// The A2A exports (experiment 4, n,col-a,part-taskw,done-yes): two real lines of each file,
/// excerpted (the specification's lines 273413 and 602287 of 1.4 GB, equal to the
/// implementation's lines 3 and 325). `Working`, `Completed` and `Canceled` are each a `State`
/// unit variant and a one-field executor message (msgs.rs:24-29, :86-90): three C13u warnings
/// per file, specification first; the sets are equal, so C13 passes and the join conforms.
#[test]
fn c13u_a2a_exports_warn_on_working_completed_canceled() {
    let s = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c13u_a2a_spec.jsonl");
    let i = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c13u_a2a_impl.jsonl");
    let warns: String = ["specification", "implementation"].iter().flat_map(|side| {
        ["Canceled", "Completed", "Working"].map(|t| c13u_warning(&format!("\"{t}\""), "{0, 1}", side))
    }).collect();
    assert_eq!(conf_join(&["--check-pairing", s, i]), (format!("{warns}pairing: ok\n"), String::new(), 0));
    let (o, e, code) = conf_join(&[s, i]);
    let prefixed: String = warns.lines().map(|l| format!("conf-join: {l}\n")).collect();
    assert_eq!((code, e.as_str()), (0, prefixed.as_str()), "{o}");
    assert!(o.contains("verdict: conforms\n"), "{o}");
}

/// `--help` names C13u among the rows `--check-pairing` prints.
#[test]
fn c13u_in_the_help_text() {
    let (o, e, code) = conf_join(&["--help"]);
    assert_eq!((code, e.as_str()), (0, ""));
    assert!(o.contains("with its contract row (C2, C3, C4, C6, C10, C13,\n                        C13u, C18), then `pairing: ok`"), "{o}");
}

// -------------------------------------------------------------- ONE-PARSE --
// Added by the tester (feat/pairing-oneparse). The check reads C10, C13 and C18 off the join's
// own parse of each line. Expected texts are derived from the check before the change (e228278
// pairing.rs:392-449: C10 on the raw line, then C18 and the tags only from a line the reader
// accepts, C18 after the line's C10).

/// A word of 65536 sends by A, then B's receive of `W(Tid())` after all of them: the count
/// 65536, which only a word longer than 65535 events allows in an accepted line. Under
/// `--decide` each file warns C10, then C18, for its line 2. The specification's line 3 sends
/// `ThreadId(1)` and `M(Tid())` with a count above A's word: the reader refuses it after its tags
/// were seen, so it gives no C18 and its tags no C13 warning (they would be specification-only).
#[test]
fn one_parse_c10_before_c18_and_a_refused_line_gives_no_tags() {
    let dir = scratch();
    let w = tv("W", &[&tv("Tid", &[])]);
    let sends = vec!["{\"s\":1}"; 65536].join(",");
    let mut counts = vec!["0"; 65536];
    counts.push("65536");
    let big = format!("{{\"statuses\":{{\"A\":\"done\",\"B\":\"done\"}},\"words\":{{\"A\":[{sends}],\"B\":[{{\"r\":{w}}}]}},\"counts\":[{}]}}",
        counts.join(","));
    let refused = line(&format!("[{},{}]", tv("ThreadId", &["1"]), tv("M", &[&tv("Tid", &[])])), "1").replace("\"counts\":[0,1]", "\"counts\":[0,7]");
    let s = write(&dir, "one-parse-s.jsonl", HEAD, &[big.clone(), refused]);
    let i = write(&dir, "one-parse-i.jsonl", HEAD, &[big]);
    let (ss, is) = (s.to_str().unwrap(), i.to_str().unwrap());
    let c18 = |p: &str| format!("pairing: warning: C18: {p}: line 2: a value is tagged \"Tid\", the name of an identity type; \
        if it is a process identity, the programs must send its role name instead\n");
    let c10 = |p: &str| format!("pairing: warning: C10: {p}: line 2: the count 65536 exceeds 65535; --decide refuses the join \
        if it classifies this line\n");
    let plain = format!("{}{}pairing: ok\n", c18(ss), c18(is));
    let decide = format!("{}{}{}{}pairing: ok\n", c10(ss), c18(ss), c10(is), c18(is));
    for (flags, want) in [(vec![], &plain), (vec!["--merge"], &plain), (vec!["--decide"], &decide),
        (vec!["--merge", "--decide"], &decide)] {
        let mut a = vec!["--check-pairing"];
        a.extend(flags.iter());
        a.extend([ss, is]);
        assert_eq!(conf_join(&a), (want.clone(), String::new(), 0), "{flags:?}");
    }
    // Before the join: the warnings but C10 (the check before a join does not take --decide),
    // then the join's refusal of the specification's line 3.
    let (_, e, code) = conf_join(&[ss, is]);
    let want = format!("conf-join: {}conf-join: {}conf-join: refused: {ss}: line 3: a count 7 exceeds the length 1 of `A`'s word\n",
        c18(ss), c18(is));
    assert_eq!((code, e), (2, want));
}
