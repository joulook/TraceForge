//! Coverage slices in `conf-join`, tested from the note, not
//! from the code's output. `--cover NAME=PRED` joins the specification's lines in the slice
//! against the implementation (the reverse direction) after the report and prints
//! `cover NAME: slice=N covered=C uncovered=U reached=yes|no` before the measurement block;
//! `--require NAME` turns `reached=no` into exit 1 (only 0 becomes 1).
//!
//! The files are small hand-written sorted summaries (roles `A`, `B`; every count 0). The
//! specification, by hand (`B` serves `A`'s request `Req(k)`):
//! - L1: A `s Req(1)`, B `r Req(1), s Ok(1)`
//! - L2: A `s Req(2)`, B `r Req(2), s Ok(2)`
//! - L3: A `s Req(1)`, B `r Req(1), s Fail(1)`
//! - L4: A `s Req(2)`, B `r Req(2), s Fail(2)`
//! - L5: A `s Req(3)`, B `r Req(3), s Ok(3), s Fail(3)`
//!
//! Implementations: `ok12` = {L1, L2} (conforms); `viol` = {L1, X9} with X9 (A `s Req(9)`, B
//! `r Req(9), s Ok(9)`) outside the specification (a violation, and X9 is in the `ok` slice by
//! its words but is no specification line).
//!
//! Slices and their counts, by hand:
//! - `ok` (`B: r Req step s Ok`): {L1, L2, L5}; against `ok12` covered {L1, L2}: 3/2/1, reached.
//! - `okonly` (`B: r Req step s Ok && B: no s Fail`): {L1, L2}; against `ok12` 2/2/0.
//! - `fail` (`B: has s Fail`): {L3, L4, L5}; against `ok12` 3/0/3, not reached.
//! - `none` (`B: has s Nope`): {}; 0/0/0, not reached.
//! - `two` (`A: has s Req(2) && B: has s Ok`): {L2}; against `ok12` 1/1/0, `viol` 1/0/1.
mod wg_common;

use std::path::{Path, PathBuf};
use std::process::Command;

use traceforge::conformance::slice::Slice;
use traceforge::conformance::{conf_join_cover, CoverReport};
use wg_common::*;

fn head(enumeration: &str) -> String {
    format!(
        concat!(
            "{{\"format\":1,\"minor\":1,\"tool\":\"traceforge\",\"program\":\"p\",\"size\":\"1\",",
            "\"visible\":[\"A\",\"B\"],\"roles\":[\"A\",\"B\"],\"model\":\"p2p\",",
            "\"enumeration\":\"{}\",\"encoding\":1}}"
        ),
        enumeration
    )
}

fn obs(dir: &str, tag: &str, k: i64) -> String {
    format!("{{\"{dir}\":{{\"t\":\"{tag}\",\"f\":[{k}]}}}}")
}

/// A line in the normal form: A's word, B's word, statuses, every count 0.
fn line_st(a: &[String], b: &[String], b_status: &str) -> String {
    let counts = vec!["0"; a.len() + b.len()].join(",");
    format!(
        "{{\"statuses\":{{\"A\":\"done\",\"B\":\"{b_status}\"}},\"words\":{{\"A\":[{}],\"B\":[{}]}},\"counts\":[{counts}]}}",
        a.join(","),
        b.join(",")
    )
}

fn serve(k: i64, replies: &[&str]) -> String {
    let mut b = vec![obs("r", "Req", k)];
    b.extend(replies.iter().map(|t| obs("s", t, k)));
    line_st(&[obs("s", "Req", k)], &b, "done")
}

fn l1() -> String {
    serve(1, &["Ok"])
}
fn l2() -> String {
    serve(2, &["Ok"])
}
fn l3() -> String {
    serve(1, &["Fail"])
}
fn l4() -> String {
    serve(2, &["Fail"])
}
fn l5() -> String {
    serve(3, &["Ok", "Fail"])
}
fn x9() -> String {
    serve(9, &["Ok"])
}

/// Writes a sorted file (lines in byte order, as both exporters write them).
fn write(dir: &Path, name: &str, head: &str, lines: &[String]) -> PathBuf {
    let mut ls = lines.to_vec();
    ls.sort();
    ls.dedup();
    assert_eq!(ls.len(), lines.len(), "{name}: a repeated line");
    let p = dir.join(name);
    let mut t = format!("{head}\n");
    for l in &ls {
        t.push_str(l);
        t.push('\n');
    }
    println!("--- {}\n{t}---", p.display());
    std::fs::write(&p, t).unwrap();
    p
}

struct Files {
    spec: PathBuf,
    ok12: PathBuf,
    viol: PathBuf,
    dir: PathBuf,
}

fn files() -> Files {
    let dir = scratch();
    let h = head("complete");
    Files {
        spec: write(&dir, "spec.jsonl", &h, &[l1(), l2(), l3(), l4(), l5()]),
        ok12: write(&dir, "ok12.jsonl", &h, &[l1(), l2()]),
        viol: write(&dir, "viol.jsonl", &h, &[l1(), x9()]),
        dir,
    }
}

const OK: &str = "ok=B: r Req step s Ok";
const OKONLY: &str = "okonly=B: r Req step s Ok && B: no s Fail";
const FAIL: &str = "fail=B: has s Fail";
const NONE: &str = "none=B: has s Nope";
const TWO: &str = "two=A: has s Req(2) && B: has s Ok";

fn cover(spec: &Path, imp: &Path, pred: &str) -> CoverReport {
    let sl = Slice::parse(pred).unwrap();
    let r = conf_join_cover(spec, imp, &sl).unwrap_or_else(|e| panic!("{pred}: {e}"));
    println!("{pred}: {r:?}");
    r
}

fn counts(r: &CoverReport) -> (String, usize, usize, usize, bool) {
    (
        r.name.clone(),
        r.slice,
        r.covered(),
        r.uncovered,
        r.reached(),
    )
}

// ------------------------------------------------------------- the library --

#[test]
fn cover_counts_full_partial_unreached_empty() {
    let f = files();
    let n = |s: &str| s.to_owned();
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, OKONLY)),
        (n("okonly"), 2, 2, 0, true)
    );
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, OK)),
        (n("ok"), 3, 2, 1, true)
    );
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, FAIL)),
        (n("fail"), 3, 0, 3, false)
    );
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, NONE)),
        (n("none"), 0, 0, 0, false)
    );
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, TWO)),
        (n("two"), 1, 1, 0, true)
    );
}

#[test]
fn cover_counts_specification_lines_only() {
    // `viol` has X9, in the `ok` slice by its words but no specification line: the slice counts
    // the specification's lines (L1, L2, L5), and only L1 is covered.
    let f = files();
    assert_eq!(
        counts(&cover(&f.spec, &f.viol, OK)),
        ("ok".into(), 3, 1, 2, true)
    );
    assert_eq!(
        counts(&cover(&f.spec, &f.viol, TWO)),
        ("two".into(), 1, 0, 1, false)
    );
    // the whole specification against itself: every slice line covered
    assert_eq!(
        counts(&cover(&f.spec, &f.spec, FAIL)),
        ("fail".into(), 3, 3, 0, true)
    );
    // a slice of every line: the whole specification
    assert_eq!(
        counts(&cover(&f.spec, &f.ok12, "all=A: has s Req")),
        ("all".into(), 5, 2, 3, true)
    );
}

#[test]
fn cover_takes_implementation_err_lines() {
    // The C19 refusal (status `err`) is the specification's; the implementation's `err` line is
    // read, and an `err` line is not a `done` line of the same words (L1 with B `err`).
    let f = files();
    let e = line_st(
        &[obs("s", "Req", 1)],
        &[obs("r", "Req", 1), obs("s", "Ok", 1)],
        "err",
    );
    let imp = write(&f.dir, "err.jsonl", &head("complete"), &[e, l2()]);
    assert_eq!(
        counts(&cover(&f.spec, &imp, OK)),
        ("ok".into(), 3, 1, 2, true)
    );
}

#[test]
fn cover_refuses_an_incomplete_implementation() {
    // The implementation is the indexed side of the reverse join: it must be `complete`.
    let f = files();
    let imp = write(&f.dir, "sampled.jsonl", &head("sampled"), &[l1(), l2()]);
    let sl = Slice::parse(OK).unwrap();
    let e = conf_join_cover(&f.spec, &imp, &sl).expect_err("a sampled implementation");
    println!("{e}");
}

// -------------------------------------------------------------- the binary --

fn conf_join(args: &[&str]) -> (String, String, i32) {
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .args(args)
            .output()
            .unwrap()
    };
    let r = (
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
        out.status.code().unwrap_or(-1),
    );
    println!(
        "conf-join {args:?}: exit {}\n--- stdout\n{}--- stderr\n{}---",
        r.2, r.0, r.1
    );
    r
}

fn cat<'a>(a: &[&'a str], b: &[&'a str]) -> Vec<&'a str> {
    a.iter().chain(b).copied().collect()
}

fn p(x: &Path) -> &str {
    x.to_str().unwrap()
}

const MARK: &str = "--- measurements\n";

/// stdout before the measurement block, and the block (which must be there, once).
fn split(out: &str) -> (&str, &str) {
    assert_eq!(out.matches(MARK).count(), 1, "{out}");
    let i = out.find(MARK).unwrap();
    assert!(i == 0 || out[..i].ends_with('\n'), "{out}");
    (&out[..i], &out[i..])
}

fn cover_lines(out: &str) -> Vec<&str> {
    out.lines().filter(|l| l.starts_with("cover ")).collect()
}

#[test]
fn without_cover_no_cover_line_and_same_exit() {
    let f = files();
    for merge in [false, true] {
        let mut a = vec![];
        if merge {
            a.push("--merge");
        }
        let (o, _, c) = conf_join(&cat(&a, &[p(&f.spec), p(&f.ok12)]));
        assert_eq!(c, 0);
        assert!(cover_lines(&o).is_empty(), "{o}");
        split(&o);
        let (o, _, c) = conf_join(&cat(&a, &[p(&f.spec), p(&f.viol)]));
        assert_eq!(c, 1);
        assert!(cover_lines(&o).is_empty(), "{o}");
        split(&o);
    }
}

#[test]
fn cover_lines_in_order_after_the_report_before_the_measurements() {
    let f = files();
    for merge in [false, true] {
        let m: &[&str] = if merge { &["--merge"] } else { &[] };
        let (plain, _, c0) = conf_join(&cat(m, &[p(&f.spec), p(&f.ok12)]));
        assert_eq!(c0, 0);
        let (report, _) = split(&plain);
        let (o, _, c) = conf_join(&cat(
            m,
            &[
                "--cover",
                FAIL,
                "--cover",
                OK,
                "--cover",
                NONE,
                "--cover",
                OKONLY,
                p(&f.spec),
                p(&f.ok12),
            ],
        ));
        assert_eq!(c, 0, "no --require: the exit code is the join's");
        let (before, block) = split(&o);
        let want = concat!(
            "cover fail: slice=3 covered=0 uncovered=3 reached=no\n",
            "cover ok: slice=3 covered=2 uncovered=1 reached=yes\n",
            "cover none: slice=0 covered=0 uncovered=0 reached=no\n",
            "cover okonly: slice=2 covered=2 uncovered=0 reached=yes\n",
        );
        // the report unchanged, then exactly the cover lines, in the order given
        assert_eq!(before, format!("{report}{want}"), "merge={merge}");
        assert!(cover_lines(block).is_empty(), "{block}");
    }
}

#[test]
fn require_raises_zero_to_one_only_when_not_reached() {
    let f = files();
    let (s, ok12, viol) = (p(&f.spec), p(&f.ok12), p(&f.viol));
    // reached: 0
    let (o, _, c) = conf_join(&["--cover", OK, "--require", "ok", s, ok12]);
    assert_eq!(c, 0, "{o}");
    // not reached: 1 (the report still conforms; the cover line is printed)
    let (o, _, c) = conf_join(&["--cover", FAIL, "--require", "fail", s, ok12]);
    assert_eq!(c, 1);
    assert_eq!(
        cover_lines(&o),
        vec!["cover fail: slice=3 covered=0 uncovered=3 reached=no"]
    );
    // an empty slice is never reached
    let (_, _, c) = conf_join(&["--cover", NONE, "--require", "none", s, ok12]);
    assert_eq!(c, 1);
    // `--require` before its `--cover`, with --merge
    let (_, _, c) = conf_join(&[
        "--merge",
        "--require",
        "fail",
        "--cover",
        OK,
        "--cover",
        FAIL,
        s,
        ok12,
    ]);
    assert_eq!(c, 1);
    // an unreached slice that is not required: 0
    let (_, _, c) = conf_join(&["--cover", FAIL, "--cover", OK, "--require", "ok", s, ok12]);
    assert_eq!(c, 0);
    // two required, one reached, one not: 1
    let (_, _, c) = conf_join(&[
        "--cover",
        FAIL,
        "--cover",
        OK,
        "--require",
        "ok",
        "--require",
        "fail",
        s,
        ok12,
    ]);
    assert_eq!(c, 1);
    // a violation stays 1, required slice reached or not
    let (o, _, c) = conf_join(&["--cover", TWO, "--require", "two", s, viol]);
    assert_eq!(c, 1);
    assert_eq!(
        cover_lines(&o),
        vec!["cover two: slice=1 covered=0 uncovered=1 reached=no"]
    );
    let (_, _, c) = conf_join(&["--cover", OK, "--require", "ok", s, viol]);
    assert_eq!(c, 1);
}

#[test]
fn refusals_exit_2() {
    let f = files();
    let (s, ok12) = (p(&f.spec), p(&f.ok12));
    let sampled = write(&f.dir, "sampled.jsonl", &head("sampled"), &[l1(), l2()]);
    let cases: Vec<(&str, Vec<&str>, &str)> = vec![
        (
            "require without any cover",
            vec!["--require", "ok", s, ok12],
            "--require ok: no --cover names it",
        ),
        (
            "require naming another cover",
            vec!["--cover", OK, "--require", "fail", s, ok12],
            "--require fail: no --cover names it",
        ),
        (
            "duplicate slice name",
            vec!["--cover", OK, "--cover", "ok=B: has s Fail", s, ok12],
            "the slice `ok` is named twice",
        ),
        (
            "bad predicate",
            vec!["--cover", "ok=B: has q Req", s, ok12],
            "expected `s` or `r`",
        ),
        (
            "predicate without a name",
            vec!["--cover", "B: has s Req", s, ok12],
            "no `NAME=`",
        ),
        (
            "cover without a value",
            vec![s, ok12, "--cover"],
            "--cover takes a value",
        ),
        (
            "require without a value",
            vec!["--cover", OK, s, ok12, "--require"],
            "--require takes a value",
        ),
        (
            "check-pairing with cover",
            vec!["--check-pairing", "--cover", OK, s, ok12],
            "--check-pairing takes only --merge and --decide",
        ),
        (
            "a failing cover join",
            vec!["--cover", OK, s, p(&sampled)],
            "conf-join: refused: --cover ok:",
        ),
    ];
    for (what, args, msg) in cases {
        let (o, e, c) = conf_join(&args);
        assert_eq!(c, 2, "{what}");
        assert!(e.contains(msg), "{what}: stderr `{e}` lacks `{msg}`");
        assert!(cover_lines(&o).is_empty(), "{what}: {o}");
    }
    // The failing cover join comes after the report: the join itself has no verdict (0 without
    // --cover), and the measurement block is still printed.
    let (o, _, c) = conf_join(&[s, p(&sampled)]);
    assert_eq!(c, 0, "{o}");
    let (o, _, _) = conf_join(&["--cover", OK, s, p(&sampled)]);
    split(&o);
}

// ------------------------------------------ counts, `n`, escapes --
//
// Coverage follows the forward join with the roles swapped (`SetIndex::covers`): a query line
// is covered iff the index holds a line of the same signature (statuses and words) whose count
// vector is pointwise `<=` the query's. Forward: an implementation line is covered by a
// specification line `<=` it; reverse (`--cover`): a specification line is covered by an
// implementation line `<=` it. `n` is outside the normal form and never decides coverage.
//
// Lines `m(k, [a, b])`: A `s M(k)`, B `r M(k)`; counts `[a, b]` (A's event, then B's).
// Specification / implementation, by signature, and the verdicts by hand:
// - k=1: spec {[1,1] n=3}, impl {[0,1] n=5}. Forward: [1,1] <= [0,1] no, impl line uncovered.
//   Reverse: [0,1] <= [1,1], spec line covered.
// - k=2: spec {[0,1]}, impl {[1,1] n=1}. Forward covered; reverse [1,1] <= [0,1] no, uncovered.
// - k=3: spec {[0,1] n=2, [1,1] n=7}, impl {[0,1] n=9}. Forward covered; reverse both spec lines
//   covered by the one impl line (2 of 2; text equality would give 1 of 2).
// - k=4: spec {[0,1]}, impl {[1,0]}. Incomparable: uncovered both ways.

fn m(k: i64, c: [u8; 2], n: Option<u64>) -> String {
    let n = n.map(|n| format!(",\"n\":{n}")).unwrap_or_default();
    format!(
        "{{\"statuses\":{{\"A\":\"done\",\"B\":\"done\"}},\"words\":{{\"A\":[{}],\"B\":[{}]}},\"counts\":[{},{}]{n}}}",
        obs("s", "M", k),
        obs("r", "M", k),
        c[0],
        c[1]
    )
}

/// The normal form of a line: the line without its `n`.
fn key_of(l: &str) -> String {
    match l.rfind(",\"n\":") {
        Some(i) => format!("{}}}", &l[..i]),
        None => l.to_owned(),
    }
}

/// Writes the lines sorted by their normal form (as the writers do), `n` kept.
fn write_keyed(dir: &Path, name: &str, lines: &[String]) -> PathBuf {
    let mut ls = lines.to_vec();
    ls.sort_by_key(|l| key_of(l));
    write_raw(dir, name, &ls)
}

/// Writes the lines in the order given (a complete file).
fn write_raw(dir: &Path, name: &str, lines: &[String]) -> PathBuf {
    let p = dir.join(name);
    let mut t = format!("{}\n", head("complete"));
    for l in lines {
        t.push_str(l);
        t.push('\n');
    }
    println!("--- {}\n{t}---", p.display());
    std::fs::write(&p, t).unwrap();
    p
}

fn counted_pair() -> (PathBuf, PathBuf) {
    let dir = scratch();
    let spec = write_keyed(
        &dir,
        "spec.jsonl",
        &[
            m(1, [1, 1], Some(3)),
            m(2, [0, 1], None),
            m(3, [0, 1], Some(2)),
            m(3, [1, 1], Some(7)),
            m(4, [0, 1], None),
        ],
    );
    let imp = write_keyed(
        &dir,
        "impl.jsonl",
        &[
            m(1, [0, 1], Some(5)),
            m(2, [1, 1], Some(1)),
            m(3, [0, 1], Some(9)),
            m(4, [1, 0], None),
        ],
    );
    (spec, imp)
}

#[test]
fn cover_follows_count_vectors_not_text_equality() {
    let (spec, imp) = counted_pair();
    let n = |s: &str| s.to_owned();
    assert_eq!(
        counts(&cover(&spec, &imp, "k1=A: has s M(1)")),
        (n("k1"), 1, 1, 0, true)
    );
    assert_eq!(
        counts(&cover(&spec, &imp, "k2=A: has s M(2)")),
        (n("k2"), 1, 0, 1, false)
    );
    assert_eq!(
        counts(&cover(&spec, &imp, "k3=A: has s M(3)")),
        (n("k3"), 2, 2, 0, true)
    );
    assert_eq!(
        counts(&cover(&spec, &imp, "k4=A: has s M(4)")),
        (n("k4"), 1, 0, 1, false)
    );
    assert_eq!(
        counts(&cover(&spec, &imp, "all=A: has s M")),
        (n("all"), 5, 3, 2, true)
    );
}

#[test]
fn cover_is_the_forward_join_with_the_roles_swapped() {
    let (spec, imp) = counted_pair();
    // Forward: impl lines k1 and k4 uncovered (a violation, 2 lines).
    let (o, _, c) = conf_join(&["--merge", "--cover", "all=A: has s M", p(&spec), p(&imp)]);
    assert_eq!(c, 1);
    assert!(o.contains("uncovered: 2\n"), "{o}");
    assert_eq!(
        cover_lines(&o),
        vec!["cover all: slice=5 covered=3 uncovered=2 reached=yes"]
    );
    // The forward join of the swapped pair: its implementation (our spec) has 2 uncovered
    // lines (k2 and k4), the cover's `uncovered`.
    let (o, _, c) = conf_join(&["--merge", p(&imp), p(&spec)]);
    assert_eq!(c, 1);
    assert!(o.contains("uncovered: 2\n"), "{o}");
    // and the swapped pair's cover of all the original implementation's lines: k2 and k3
    // covered (spec [0,1] <= [1,1] and [0,1] <= [0,1]), k1 and k4 not, the forward verdicts.
    let (o, _, _) = conf_join(&["--merge", "--cover", "all=A: has s M", p(&imp), p(&spec)]);
    assert_eq!(
        cover_lines(&o),
        vec!["cover all: slice=4 covered=2 uncovered=2 reached=yes"]
    );
}

#[test]
fn direction_decides_the_exit_code() {
    let dir = scratch();
    // Forward conforms, reverse not reached: 0, and 1 with --require.
    let spec = write_keyed(&dir, "s2.jsonl", &[m(2, [0, 1], None)]);
    let imp = write_keyed(&dir, "i2.jsonl", &[m(2, [1, 1], Some(4))]);
    let (o, _, c) = conf_join(&["--cover", "k2=A: has s M(2)", p(&spec), p(&imp)]);
    assert_eq!(c, 0, "{o}");
    assert_eq!(
        cover_lines(&o),
        vec!["cover k2: slice=1 covered=0 uncovered=1 reached=no"]
    );
    let (_, _, c) = conf_join(&[
        "--cover",
        "k2=A: has s M(2)",
        "--require",
        "k2",
        p(&spec),
        p(&imp),
    ]);
    assert_eq!(c, 1);
    // Forward violation, reverse reached: 1 whatever --require says.
    let spec = write_keyed(&dir, "s1.jsonl", &[m(1, [1, 1], Some(2))]);
    let imp = write_keyed(&dir, "i1.jsonl", &[m(1, [0, 1], None)]);
    let (o, _, c) = conf_join(&[
        "--cover",
        "k1=A: has s M(1)",
        "--require",
        "k1",
        p(&spec),
        p(&imp),
    ]);
    assert_eq!(c, 1, "{o}");
    assert_eq!(
        cover_lines(&o),
        vec!["cover k1: slice=1 covered=1 uncovered=0 reached=yes"]
    );
}

#[test]
fn n_never_decides_coverage() {
    let dir = scratch();
    // The same line with n=2 and n=9, and without n: covered; slice counts lines, not n.
    let spec = write_keyed(
        &dir,
        "s.jsonl",
        &[m(3, [0, 1], Some(2)), m(4, [0, 1], Some(6))],
    );
    for (name, n) in [("a.jsonl", Some(9)), ("b.jsonl", None)] {
        let imp = write_keyed(&dir, name, &[m(3, [0, 1], n)]);
        assert_eq!(
            counts(&cover(&spec, &imp, "all=A: has s M")),
            ("all".to_owned(), 2, 1, 1, true)
        );
    }
}

// ----------------------------------- the filtered diagnostic names in-slice lines --

const OKS: &str = "ok=B: has s Ok";

#[test]
fn filtered_out_of_order_names_the_earlier_in_slice_line() {
    let f = files();
    // line 2 in the slice; lines 3-4 outside it (themselves descending, skipped unchecked);
    // line 5 in the slice and before line 2 in byte order.
    let spec = write_raw(
        &f.dir,
        "unsorted.jsonl",
        &[
            serve(2, &["Ok"]),
            serve(9, &["Fail"]),
            serve(1, &["Fail"]),
            serve(1, &["Ok"]),
        ],
    );
    let want = format!(
        "{}: line 5: the file is not sorted: the line precedes line 2 in byte order",
        spec.display()
    );
    let e = conf_join_cover(&spec, &f.ok12, &Slice::parse(OKS).unwrap())
        .expect_err("an out-of-order slice");
    assert!(e.to_string().contains(&want), "{e}");
    // The binary: the in-memory main join takes the unsorted file; the cover join refuses it.
    let (o, err, c) = conf_join(&["--cover", OKS, p(&spec), p(&f.ok12)]);
    assert_eq!(c, 2, "{o}");
    assert!(
        err.contains(&format!("conf-join: refused: --cover ok: {want}")),
        "{err}"
    );
    let (_, _, c) = conf_join(&[p(&spec), p(&f.ok12)]);
    assert_eq!(c, 0);
}

#[test]
fn filtered_repeat_names_the_earlier_in_slice_line() {
    let f = files();
    let spec = write_raw(
        &f.dir,
        "repeat.jsonl",
        &[
            serve(1, &["Ok"]),
            serve(3, &["Fail"]),
            serve(4, &["Fail"]),
            serve(1, &["Ok"]),
        ],
    );
    let e = conf_join_cover(&spec, &f.ok12, &Slice::parse(OKS).unwrap())
        .expect_err("a repeated slice line");
    let want = format!("{}: line 5 repeats line 2", spec.display());
    assert!(e.to_string().contains(&want), "{e}");
    // Unfiltered (the implementation side of the cover join): the previous line, as before.
    let imp = write_raw(&f.dir, "irep.jsonl", &[l1(), l1()]);
    let e = conf_join_cover(&f.spec, &imp, &Slice::parse(OKS).unwrap())
        .expect_err("a repeated implementation line");
    let want = format!("{}: line 3 repeats line 2", imp.display());
    assert!(e.to_string().contains(&want), "{e}");
}

#[test]
fn unsupported_escape_refused_by_the_binary() {
    let f = files();
    for (pred, c) in [
        (r#"e=B: has s Ok("\A")"#, 'A'),
        (r#"e=B: has s Ok("\x")"#, 'x'),
    ] {
        let (o, err, code) = conf_join(&["--cover", pred, p(&f.spec), p(&f.ok12)]);
        assert_eq!(code, 2, "{o}");
        assert!(
            err.contains(&format!("an unsupported escape `\\{c}`")),
            "{err}"
        );
        assert!(cover_lines(&o).is_empty(), "{o}");
    }
}
