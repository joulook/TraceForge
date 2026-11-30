//! The default-build half of the interchange tests (`H`, ruling Q15: the split
//! of `interchange_tests.rs` by the tester): J3's reader tests T12–T14 and G1's
//! generic tests (G-T1, T2, T6, T-P, T7, T7b, T7c, T8, T9), which use no
//! fixture (`Prog` reads `program::Entry`), and H's default-build tests (A1, A2,
//! F, G; `criteria/H.md` H-2). The fixture-based rest stays in
//! `interchange_tests.rs` behind `fixture-tests` and imports the shared helpers
//! from here.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use serde_json::Value;
use crate::{thread, Config, ConsType};
use crate::conformance::config::{ConfBuilder, ConfConfig, Engine, IndexKind};
use crate::conformance::interchange::{conf_join, encode_generic, export, model_name, normal_line, ExportError, ExportHeader, ExportStats, JoinReport, ThreadName, ThreadNames, Verdict};
use crate::msg::Val;
use crate::program::{run_cli, Entry, Program};

/// Writes a line to stderr (the closed `s5_tests` emission scan forbids the
/// print macros in every file under `conformance/` but its test-only list).
macro_rules! note {
    ($($arg:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr(), $($arg)*);
    }};
}

/// A recreated scratch directory under the system temp dir (`TMPDIR`).
pub(super) fn scratch(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("j3-tests-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("conformance: J3: a scratch directory");
    d
}
pub(super) fn named<F: FnOnce() + Send + 'static>(n: &str, f: F) -> thread::JoinHandle<()> {
    thread::Builder::new().name(n.to_string()).spawn(f).unwrap()
}
/// A file's header and its summary lines as written.
pub(super) fn read_jsonl(path: &Path) -> (Value, Vec<String>) {
    let text = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("conformance: J3: {}: {e}", path.display()));
    let mut it = text.lines();
    let head: Value = serde_json::from_str(it.next().expect("conformance: J3: a header"))
        .unwrap_or_else(|e| panic!("conformance: J3: {}: the header: {e}", path.display()));
    (head, it.map(str::to_owned).collect())
}
pub(super) fn visible_of(head: &Value) -> Vec<String> {
    head["visible"]
        .as_array()
        .expect("conformance: J3: a visible list")
        .iter()
        .map(|v| v.as_str().unwrap().to_owned())
        .collect()
}
/// `G1` stage B: the generic export of a `Entry` (J3's hand path is removed).
pub(super) fn ex(
    cc: &ConfConfig,
    p: &Entry,
    h: &ExportHeader,
    path: &Path,
) -> Result<ExportStats, ExportError> {
    let p = Arc::clone(p);
    export(cc, move || p(), h, path)
}
// =========================================================================
// Small programs: T3 (E5), T4 (⊥, U16), T5 (the header), T7 (X4)
// =========================================================================

/// A configuration for a small program: FIFO, seed 0, the given names, the
/// stateful engine under `Set`.
pub(super) fn small_cc(names: &[&str], model: ConsType) -> ConfConfig {
    ConfBuilder::new()
        .config(Config::builder().with_cons_type(model).with_seed(0).build())
        .visible_threads(names.iter().map(|s| (*s).to_owned()))
        .engine(Engine::Stateful)
        .index(IndexKind::Set)
        .build()
        .expect("conformance: J3: a small configuration")
}
pub(super) fn header(program: &str) -> ExportHeader {
    ExportHeader {
        program: program.to_owned(),
        size: "k1".to_owned(),
    }
}
// =========================================================================
// The reader: T11–T15, T17 (scratch files)
// =========================================================================

pub(super) const AB: &str = r#"{"format":1,"tool":"t","program":"p","size":"s","visible":["a","b"],"model":"p2p","enumeration":"complete","encoding":1}"#;
/// A header with `enumeration` set (and the rest as `AB`).
pub(super) fn head_with(enumeration: &str) -> String {
    AB.replace("\"complete\"", &format!("\"{enumeration}\""))
}
/// Writes `lines` under `head` to `dir/name`.
pub(super) fn file<S: AsRef<str>>(dir: &Path, name: &str, head: &str, lines: &[S]) -> PathBuf {
    let p = dir.join(name);
    let mut text = format!("{head}\n");
    for l in lines {
        text.push_str(l.as_ref());
        text.push('\n');
    }
    std::fs::write(&p, text).unwrap();
    p
}
/// A line over names `a`, `b`: `a` sends `Acq(0)`, `b` receives it; `ab` the
/// count of `a`'s events before `b`'s receive.
pub(super) fn ab_line(ab: u32) -> String {
    format!(
        r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{{"s":{{"t":"Acq","f":[0]}}}}],"b":[{{"r":{{"t":"Acq","f":[0]}}}}]}},"counts":[0,{ab}]}}"#
    )
}
/// `B` (MEAS-0): `run_cli`'s text split at the measurement block's marker
/// line (`--- measurements` at a line start): the subcommand's own text, and
/// the block from its marker to the end, if there is one.
pub(super) fn split_block(text: &str) -> (String, Option<String>) {
    const MARKER: &str = "--- measurements\n";
    if text.starts_with(MARKER) {
        return (String::new(), Some(text.to_owned()));
    }
    match text.find(&format!("\n{MARKER}")) {
        Some(i) => (text[..=i].to_owned(), Some(text[i + 1..].to_owned())),
        None => (text.to_owned(), None),
    }
}
pub(super) fn join_ok(spec: &Path, imp: &Path) -> JoinReport {
    conf_join(spec, imp).unwrap_or_else(|e| panic!("conformance: J3: refused: {e}"))
}
pub(super) fn join_err(spec: &Path, imp: &Path) -> String {
    match conf_join(spec, imp) {
        Err(e) => e.to_string(),
        Ok(r) => panic!("conformance: J3: accepted: {}", r.render()),
    }
}
/// **T12** (R1, R2; rulings Q8, Q9): the reader's refusals, each on a scratch
/// file, each naming the file (and the line where one is at fault); the two
/// messages of Q9 distinct. Failing direction: a refusal removed (the case
/// accepted).
#[test]
fn t12_the_readers_refusals() {
    let dir = scratch("t12");
    let ok = ab_line(1);
    let spec = file(&dir, "spec.jsonl", AB, &[&ok]);
    let line = |name: &str, l: &str| file(&dir, name, AB, &[l]);
    let cases: Vec<(&str, PathBuf, PathBuf, &str)> = vec![
        (
            "format 2",
            spec.clone(),
            file(
                &dir,
                "f2.jsonl",
                &AB.replace("\"format\":1", "\"format\":2"),
                &[&ok],
            ),
            "`format` is not 1",
        ),
        (
            "encoding 2",
            spec.clone(),
            file(
                &dir,
                "e2.jsonl",
                &AB.replace("\"encoding\":1", "\"encoding\":2"),
                &[&ok],
            ),
            "`encoding` is not 1",
        ),
        (
            "unequal visible",
            spec.clone(),
            file(
                &dir,
                "v.jsonl",
                &AB.replace(r#"["a","b"]"#, r#"["a","c"]"#),
                &[] as &[&str],
            ),
            "`visible` lists differ",
        ),
        (
            "a sampled specification",
            file(&dir, "ss.jsonl", &head_with("sampled"), &[&ok]),
            spec.clone(),
            "not `complete`",
        ),
        (
            "a bounded specification",
            file(&dir, "sb.jsonl", &head_with("bounded"), &[&ok]),
            spec.clone(),
            "not `complete`",
        ),
        (
            "an aborted specification",
            file(&dir, "sa.jsonl", &head_with("aborted"), &[&ok]),
            spec.clone(),
            "not `complete`",
        ),
        (
            "a missing name key",
            spec.clone(),
            line(
                "mk.jsonl",
                &ok.replace(r#""b":"done""#, "")
                    .replace("{\"a\":\"done\",}", "{\"a\":\"done\"}"),
            ),
            "not the visible names",
        ),
        (
            "an extra name key",
            spec.clone(),
            line(
                "xk.jsonl",
                &ok.replace(r#""b":"done"}"#, r#""b":"done","c":"done"}"#),
            ),
            "not the visible names",
        ),
        (
            "an unknown status",
            spec.clone(),
            line(
                "us.jsonl",
                &ok.replace(r#""a":"done""#, r#""a":"finished""#),
            ),
            "unknown status",
        ),
        (
            "an observation key",
            spec.clone(),
            line("ok.jsonl", &ok.replace(r#"{"s":{"t""#, r#"{"x":{"t""#)),
            "is not {\"s\":V}",
        ),
        (
            "counts too short",
            spec.clone(),
            line("cs.jsonl", &ok.replace("[0,1]", "[0]")),
            "`counts` has 1 entries, not 2",
        ),
        (
            "counts too long",
            spec.clone(),
            line("cl.jsonl", &ok.replace("[0,1]", "[0,1,0]")),
            "`counts` has 3 entries, not 2",
        ),
        (
            "a count above the word",
            spec.clone(),
            line("ca.jsonl", &ok.replace("[0,1]", "[0,2]")),
            "exceeds the length 1",
        ),
        (
            "a float",
            spec.clone(),
            line("fl.jsonl", &ok.replace(r#"[0]}}],"b""#, r#"[0.5]}}],"b""#)),
            "invalid in format version 1",
        ),
        (
            "1.0",
            spec.clone(),
            line("f1.jsonl", &ok.replace(r#"[0]}}],"b""#, r#"[1.0]}}],"b""#)),
            "invalid in format version 1",
        ),
        (
            "null as a value",
            spec.clone(),
            line(
                "nu.jsonl",
                &ok.replace(r#"{"s":{"t":"Acq","f":[0]}}"#, r#"{"s":null}"#),
            ),
            "is not {\"s\":V}",
        ),
        (
            "null inside a value",
            spec.clone(),
            line("ni.jsonl", &ok.replace(r#"[0]}}],"b""#, r#"[null]}}],"b""#)),
            "`null` other than ⊥ is invalid in format version 1",
        ),
        (
            "an object without t",
            spec.clone(),
            line(
                "ot.jsonl",
                &ok.replace(r#"{"s":{"t":"Acq","f":[0]}}"#, r#"{"s":{"f":[0]}}"#),
            ),
            "invalid in format version 1",
        ),
        (
            "a map",
            spec.clone(),
            line(
                "mp.jsonl",
                &ok.replace(
                    r#"{"s":{"t":"Acq","f":[0]}}"#,
                    r#"{"s":{"t":"Acq","f":[0],"k":1}}"#,
                ),
            ),
            "invalid in format version 1",
        ),
        // G1-2: a string, a boolean and a list are accepted now (G-T9).
        (
            "an integer above i64",
            spec.clone(),
            line(
                "ib.jsonl",
                &ok.replace(r#"[0]}}],"b""#, r#"[9223372036854775808]}}],"b""#),
            ),
            "invalid in format version 1",
        ),
        ("not JSON", spec.clone(), line("nj.jsonl", "{"), "not JSON"),
        (
            "an empty file",
            spec.clone(),
            {
                let p = dir.join("empty.jsonl");
                std::fs::write(&p, "").unwrap();
                p
            },
            "the file is empty",
        ),
    ];
    let mut seen_messages = BTreeSet::new();
    for (what, s, i, want) in &cases {
        let e = join_err(s, i);
        assert!(
            e.contains(want),
            "conformance: J3: {what}: `{e}` lacks `{want}`"
        );
        if *what != "unequal visible" {
            let blamed = if e.contains(&s.display().to_string()) {
                s
            } else {
                i
            };
            assert!(
                e.starts_with(&blamed.display().to_string()),
                "conformance: J3: {what}: no file named: {e}"
            );
        }
        if *what != "unequal visible"
            && !what.ends_with("specification")
            && *what != "an empty file"
        {
            assert!(
                e.contains(": line "),
                "conformance: J3: {what}: no line number: {e}"
            );
        }
        seen_messages.insert(want.to_string());
    }
    assert!(seen_messages
        .iter()
        .any(|m| m.contains("invalid in format version 1")));
}
/// The six cases of T13 and of T16 (c)–(h): a `sampled`, `bounded` or `aborted`
/// implementation, all covered or with one uncovered line, against a
/// specification holding `ab_line(1)`: (name, spec, impl, the verdict line, the
/// uncovered lines, the exit code).
pub(super) fn label_cases(dir: &Path) -> Vec<(String, PathBuf, PathBuf, String, Vec<String>, u8)> {
    let spec = file(dir, "lspec.jsonl", AB, &[&ab_line(1)]);
    let mut out = Vec::new();
    for (en, suffix) in [
        ("sampled", " (sampled)"),
        ("bounded", " (partial)"),
        ("aborted", " (partial)"),
    ] {
        let covered = file(
            dir,
            &format!("{en}-covered.jsonl"),
            &head_with(en),
            &[&ab_line(1)],
        );
        let word = if en == "sampled" {
            "no verdict"
        } else {
            "conforms"
        };
        out.push((
            format!("{en} covered"),
            spec.clone(),
            covered,
            format!("verdict: {word}{suffix}"),
            vec![],
            0,
        ));
        let unc = file(
            dir,
            &format!("{en}-uncovered.jsonl"),
            &head_with(en),
            &[&ab_line(1), &ab_line(0)],
        );
        out.push((
            format!("{en} uncovered"),
            spec.clone(),
            unc,
            format!("verdict: violation{suffix}"),
            vec![format!("not-found {}", ab_line(0))],
            1,
        ));
    }
    out
}
/// **T13** (R1): through the library, the six cases' verdict, label, uncovered
/// lines and exit code. Failing directions: a sampled all-covered result read
/// `conforms`; the `(partial)` label dropped for `aborted`.
#[test]
fn t13_the_sampled_and_partial_labels() {
    let dir = scratch("t13");
    for (name, spec, imp, verdict, uncovered, exit) in label_cases(&dir) {
        let r = join_ok(&spec, &imp);
        let text = r.render();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[2], verdict, "conformance: J3: {name}");
        assert_eq!(
            lines[3],
            format!("uncovered: {}", uncovered.len()),
            "conformance: J3: {name}"
        );
        let got: Vec<String> = lines[4..].iter().map(|s| (*s).to_owned()).collect();
        assert_eq!(got, uncovered, "conformance: J3: {name}");
        assert_eq!(r.exit_code(), exit, "conformance: J3: {name}");
        assert_eq!(
            r.verdict == Verdict::Conforms,
            verdict.starts_with("verdict: conforms")
        );
    }
}
/// **T14** (R4, ruling Q4): the result does not depend on the lines' order or
/// on `n`; a repeated line is refused naming both line numbers — once byte-equal,
/// once differing only by `n`. Failing directions: the duplicate check removed;
/// one line number reported.
#[test]
fn t14_set_semantics_and_the_duplicate_refusal() {
    let dir = scratch("t14");
    let l1 = ab_line(1);
    let l0 = ab_line(0);
    let spec = file(&dir, "spec.jsonl", AB, &[&l1]);
    let a = join_ok(&spec, &file(&dir, "i1.jsonl", AB, &[&l1, &l0]));
    let b = join_ok(&spec, &file(&dir, "i2.jsonl", AB, &[&l0, &l1]));
    let with_n = |l: &str, n: u32| format!("{},\"n\":{n}}}", &l[..l.len() - 1]);
    let c = join_ok(
        &spec,
        &file(&dir, "i3.jsonl", AB, &[&with_n(&l0, 7), &with_n(&l1, 3)]),
    );
    let set = |r: &JoinReport| {
        r.uncovered
            .iter()
            .map(|(c, l)| (c.name(), l.clone()))
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(
        (a.verdict, set(&a)),
        (b.verdict, set(&b)),
        "conformance: J3: R4 order"
    );
    assert_eq!(
        (a.verdict, set(&a)),
        (c.verdict, set(&c)),
        "conformance: J3: R4 n"
    );
    // the specification's order and `n` likewise
    let spec2 = file(&dir, "spec2.jsonl", AB, &[&with_n(&l1, 99)]);
    assert_eq!(
        set(&join_ok(&spec2, &file(&dir, "i4.jsonl", AB, &[&l1, &l0]))),
        set(&a)
    );
    // duplicates: byte-equal, and differing only by `n`
    for (name, lines) in [
        ("byte-equal", vec![l1.clone(), l0.clone(), l1.clone()]),
        (
            "by n only",
            vec![with_n(&l1, 1), l0.clone(), with_n(&l1, 2)],
        ),
    ] {
        let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
        let imp = file(
            &dir,
            &format!("dup-{}.jsonl", name.replace(' ', "-")),
            AB,
            &refs,
        );
        let e = join_err(&spec, &imp);
        assert!(
            e.contains("line 4") && e.contains("repeats line 2"),
            "conformance: J3: Q4 {name}: {e}"
        );
        let in_spec = file(
            &dir,
            &format!("dups-{}.jsonl", name.replace(' ', "-")),
            AB,
            &refs,
        );
        let e = join_err(&in_spec, &spec);
        assert!(
            e.contains("line 4") && e.contains("repeats line 2"),
            "conformance: J3: Q4 {name} (spec): {e}"
        );
    }
}
// =========================================================================
// G1 (the tester's; `criteria/G1.md` G1-7, `log/dev/G1.derived.md` addendum A)
// =========================================================================
//
// The generic path beside J3's hand path (stage A): the grammar, the
// refusals, hand = generic, `ThreadId`, the preconditions, the shared main,
// the models, the reader's extension; gates (1) and (2) on the 74 (ignored).

fn gen(v: Val) -> Result<String, ExportError> {
    encode_generic(&v, &ThreadNames::new())
}
fn gen_ok<T: crate::msg::Message + 'static>(x: T) -> String {
    let v = Val::new(x);
    let text = format!("{:?}", &*v.val);
    gen(v).unwrap_or_else(|e| panic!("conformance: G1: `{text}` refused: {e}"))
}
#[derive(Clone, Debug, PartialEq)]
struct GUnit;
#[derive(Clone, Debug, PartialEq)]
struct GTup(i32, u8);
#[derive(Clone, Debug, PartialEq)]
struct GRec {
    a: i64,
    b: bool,
}
#[derive(Clone, Debug, PartialEq)]
enum GE {
    U,
    T(String),
    S { x: Vec<u8>, y: Option<u8> },
}
#[derive(Clone, Debug, PartialEq)]
struct GW<T> {
    v: T,
}
#[derive(Clone, Debug, PartialEq)]
struct GSets {
    o: std::collections::BTreeSet<u32>,
    h: HashSet<String>,
}
/// **G-T1** (G1-1): the grammar on real `Debug` renderings, each expected by
/// hand (addendum A3). Failing directions: MU1 (`\u{…}` decoded as code + 1),
/// MU2 (`\0` read as `0`), MU5 (a set left in `Debug` order), MU12 (fields
/// reversed).
#[test]
fn g1_t1_the_grammar() {
    let cases: Vec<(String, &str)> = vec![
        (gen_ok(GUnit), r#"{"t":"GUnit","f":[]}"#),
        (gen_ok(GTup(-3, 7)), r#"{"t":"GTup","f":[-3,7]}"#),
        (
            gen_ok(GRec { a: i64::MIN, b: true }),
            r#"{"t":"GRec","f":[-9223372036854775808,true]}"#,
        ),
        (
            gen_ok(GRec { a: i64::MAX, b: false }),
            r#"{"t":"GRec","f":[9223372036854775807,false]}"#,
        ),
        (gen_ok(GE::U), r#"{"t":"U","f":[]}"#),
        (gen_ok(GE::T("x".to_owned())), r#"{"t":"T","f":["x"]}"#),
        (
            gen_ok(GE::S { x: vec![1, 2], y: None }),
            r#"{"t":"S","f":[[1,2],{"t":"None","f":[]}]}"#,
        ),
        (
            gen_ok(GE::S { x: vec![], y: Some(9) }),
            r#"{"t":"S","f":[[],{"t":"Some","f":[9]}]}"#,
        ),
        (gen_ok(Some(9u8)), r#"{"t":"Some","f":[9]}"#),
        (gen_ok(None::<u8>), r#"{"t":"None","f":[]}"#),
        (gen_ok([1u8, 2, 3]), "[1,2,3]"),
        (gen_ok(VecDeque::from(vec![3i16, 4])), "[3,4]"),
        (gen_ok(Vec::<u8>::new()), "[]"),
        (gen_ok(true), "true"),
        (gen_ok(-5i8), "-5"),
        (gen_ok(Box::new(GTup(1, 0))), r#"{"t":"GTup","f":[1,0]}"#),
        (gen_ok(Arc::new(GE::U)), r#"{"t":"U","f":[]}"#),
        (
            gen_ok(GW { v: GRec { a: 1, b: true } }),
            r#"{"t":"GW","f":[{"t":"GRec","f":[1,true]}]}"#,
        ),
        // sets: by the encoded bytes ("10" < "2"), not by `Ord`
        (
            gen_ok(GSets {
                o: [2u32, 10].into_iter().collect(),
                h: ["b", "a", "c"].iter().map(|s| s.to_string()).collect(),
            }),
            r#"{"t":"GSets","f":[[10,2],["a","b","c"]]}"#,
        ),
    ];
    for (got, want) in &cases {
        assert_eq!(got, want, "conformance: G1: grammar");
    }
    // strings: the expected bytes are serde_json's rendering of the original
    let strings = [
        "a\"b\\c\nd\te\rf\0g'h",
        "\u{1}\u{7f}\u{200b}x",
        "\u{301}x",
        "x\u{301}",
        "é\u{1F600}",
        "",
    ];
    for s in strings {
        let dbg = format!("{s:?}");
        let want = serde_json::to_string(s).unwrap();
        assert_eq!(
            gen_ok(s.to_owned()),
            want,
            "conformance: G1: the string {dbg}"
        );
        assert_eq!(gen_ok(s), want, "conformance: G1: the &str {dbg}");
    }
    // pins: the escapes the grammar names are really exercised (rustc 1.98.1)
    let d = format!("{:?}", "\u{1}\u{7f}\u{200b}x");
    assert!(
        d.contains("\\u{1}") && d.contains("\\u{7f}"),
        "conformance: G1: pin: {d}"
    );
    let d0 = format!("{:?}", "a\"b\\c\nd\te\rf\0g'h");
    assert!(
        d0.contains("\\0") && d0.contains("\\\"") && d0.contains("\\\\") && d0.contains("\\n"),
        "conformance: G1: pin: {d0}"
    );
    note!(
        "G-T1\t{} cases\t\\u{{200b}} renders {:?}\tleading U+301 renders {:?}",
        cases.len() + 2 * strings.len(),
        format!("{:?}", "\u{200b}"),
        format!("{:?}", "\u{301}x")
    );
}
/// A value whose `Debug` is the given text verbatim (a hand-written `Debug`).
#[derive(Clone, PartialEq)]
struct Raw(&'static str);
impl std::fmt::Debug for Raw {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
/// `finish_non_exhaustive`, as a hand `Debug` might use it.
#[derive(Clone, PartialEq)]
struct Hidden {
    a: i32,
    b: i32,
}
impl std::fmt::Debug for Hidden {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let _ = self.b;
        f.debug_struct("Hidden").field("a", &self.a).finish_non_exhaustive()
    }
}
#[derive(Clone, Debug, PartialEq)]
struct Holder {
    k: u8,
    m: HashMap<u8, u8>,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Pair2(u8);
/// Two values that render alike: `Debug` ignores the field `PartialEq` and
/// `Hash` compare (P3).
#[derive(Clone, PartialEq, Eq, Hash)]
struct Same(u8);
impl std::fmt::Debug for Same {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let _ = self.0;
        f.write_str("Same")
    }
}
/// The kind of a refusal: `Refused` with its `what`, `Unparsed`, or another.
fn refusal(v: Val) -> String {
    let text = format!("{:?}", &*v.val);
    let ty = v.type_name.clone();
    match gen(v) {
        Ok(s) => panic!("conformance: G1: `{text}` accepted as {s}"),
        Err(ExportError::Refused {
            type_name,
            rendering,
            what,
        }) => {
            assert_eq!(type_name, ty, "conformance: G1: the type named");
            assert_eq!(rendering, text, "conformance: G1: the text named");
            format!("refused: {what}")
        }
        Err(ExportError::Unparsed {
            type_name,
            rendering,
            at,
        }) => {
            assert_eq!(type_name, ty, "conformance: G1: the type named");
            assert_eq!(rendering, text, "conformance: G1: the text named");
            assert!(at <= text.len());
            "unparsed".to_owned()
        }
        Err(e) => format!("other: {e:?}"),
    }
}
/// **G-T2** (G1-1): the refusals, each naming the type and the text.
/// Failing directions: MU3 (unknown escapes accepted), MU4 (a map read as a
/// set, values dropped), MU6 (equal encodings in a set), MU7 (`..` skipped),
/// MU8 (a char read as a string), MU9 (a tuple read as a list), MU10 (a float
/// read as an integer), MU11 (the i64 bound removed).
#[test]
fn g1_t2_the_refusals() {
    let mut one = HashMap::new();
    one.insert(1u8, 2u8);
    let cases: Vec<(&str, Val, &str)> = vec![
        ("a map nested in a struct", Val::new(Holder { k: 1, m: one.clone() }), "refused: a map"),
        ("a map", Val::new(one), "refused: a map"),
        ("1.5", Val::new(1.5f64), "refused: a float"),
        ("1e-7", Val::new(1e-7f64), "refused: a float"),
        ("NaN", Val::new(f64::NAN), "refused: a float"),
        ("inf", Val::new(f64::INFINITY), "refused: a float"),
        ("-inf", Val::new(f64::NEG_INFINITY), "refused: a float"),
        ("a float in a struct", Val::new(GW { v: 2.0f32 }), "refused: a float"),
        ("a char", Val::new('x'), "refused: a char"),
        ("a char in a struct", Val::new(GW { v: 'y' }), "refused: a char"),
        ("a tuple", Val::new((1u8, 2u8)), "refused: an anonymous tuple"),
        ("the unit", Val::new(()), "refused: an anonymous tuple"),
        ("a tuple in a variant", Val::new(Some((1u8, 2u8))), "refused: an anonymous tuple"),
        (
            "finish_non_exhaustive",
            Val::new(Hidden { a: 1, b: 2 }),
            "refused: `..` (a non-exhaustive rendering)",
        ),
        (
            "an empty finish_non_exhaustive",
            Val::new(Raw("Hidden { .. }")),
            "refused: `..` (a non-exhaustive rendering)",
        ),
        ("PhantomData", Val::new(std::marker::PhantomData::<u8>), "unparsed"),
        ("a Duration", Val::new(std::time::Duration::from_millis(1500)), "refused: a float"),
        ("a range", Val::new(0..5i32), "refused: a range"),
        ("a hand Debug", Val::new(Raw("<x>")), "unparsed"),
        ("a \\x escape", Val::new(Raw(r#"S("\x01")"#)), "unparsed"),
        ("an empty \\u{}", Val::new(Raw(r#"S("\u{}")"#)), "unparsed"),
        ("a surrogate", Val::new(Raw(r#"S("\u{d800}")"#)), "unparsed"),
        ("above U+10FFFF", Val::new(Raw(r#"S("\u{110000}")"#)), "unparsed"),
        ("seven hex digits", Val::new(Raw(r#"S("\u{0000041}")"#)), "unparsed"),
        ("a path", Val::new(Raw("a::b")), "unparsed"),
        ("u64::MAX", Val::new(u64::MAX), "refused: an integer outside signed 64 bits"),
        ("i64::MAX + 1", Val::new(i64::MAX as u64 + 1), "refused: an integer outside signed 64 bits"),
        ("u128::MAX", Val::new(u128::MAX), "refused: an integer outside signed 64 bits"),
        ("i128::MIN", Val::new(i128::MIN), "refused: an integer outside signed 64 bits"),
        (
            "a set with two equal encodings",
            Val::new([Same(1), Same(2)].into_iter().collect::<HashSet<Same>>()),
            "refused: a set with two equal encodings",
        ),
    ];
    let mut bad = Vec::new();
    for (what, v, want) in cases {
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| refusal(v)))
            .unwrap_or_else(|p| {
                p.downcast_ref::<String>()
                    .cloned()
                    .unwrap_or_else(|| "a panic".to_owned())
            });
        if got != want {
            bad.push(format!("{what}: {got} (want {want})"));
        }
    }
    // the control: a set of distinct encodings is accepted
    assert_eq!(
        gen_ok([Pair2(2), Pair2(1)].into_iter().collect::<HashSet<Pair2>>()),
        r#"[{"t":"Pair2","f":[1]},{"t":"Pair2","f":[2]}]"#
    );
    assert!(bad.is_empty(), "conformance: G1: refusals:\n  {}", bad.join("\n  "));
}
// ------------------------------------------------------------ ThreadId --

#[derive(Clone, Debug, PartialEq)]
struct Who(crate::ThreadId);
fn tid(n: u32) -> crate::ThreadId {
    crate::ThreadId::try_from(format!("t{n}"))
        .unwrap_or_else(|_| panic!("conformance: G1: t{n} is no ThreadId"))
}
mod lookalike {
    /// A user type with the reserved shape (P2).
    #[derive(Clone, Debug, PartialEq)]
    pub(super) struct ThreadId {
        pub(super) opaque_id: u32,
    }
}
/// `b` receives a `Who` from `a`, which names thread `who(…)` (chosen in main).
fn who_program<F>(prefix: F, payload: fn(crate::ThreadId, Option<crate::ThreadId>) -> Who) -> Entry
where
    F: Fn() -> Option<crate::ThreadId> + Send + Sync + 'static,
{
    Arc::new(move || {
        let extra = prefix();
        let b = named("b", || {
            let _: Who = crate::recv_msg_block();
        });
        let tb = b.thread().id();
        named("a", move || {
            crate::send_msg(tb, payload(thread::current().id(), extra));
        });
    })
}
/// **G-T6** (G1-1, P2): `ThreadId` becomes the thread's name. (a) unit level:
/// a name, and the three refusals; (b) the F41 shape: the implementation
/// spawns an invisible thread first, so `a`'s raw id differs (pinned by the
/// stateful engine's report), and the two exports' bodies are equal; (c) one id
/// named `x` or `y` by a `nondet()`; (d) an unnamed thread; (e) an id absent
/// from the run. Failing directions: MU13 (an absent id rendered as its
/// number), MU14 (the unnamed check removed), MU15 (the conflict check removed),
/// MU20 (every id rendered as its number).
#[test]
fn g1_t6_thread_ids() {
    // (a)
    let mut names = ThreadNames::new();
    names.insert(3, ThreadName::Named("c0".to_owned()));
    names.insert(4, ThreadName::Unnamed);
    names.insert(5, ThreadName::Conflict("x".to_owned(), "y".to_owned()));
    assert_eq!(
        encode_generic(&Val::new(tid(3)), &names).unwrap(),
        r#""c0""#
    );
    assert_eq!(
        encode_generic(&Val::new(Who(tid(3))), &names).unwrap(),
        r#"{"t":"Who","f":["c0"]}"#
    );
    let reason = |n: u32| match encode_generic(&Val::new(Who(tid(n))), &names) {
        Err(ExportError::Thread { type_name, reason }) => {
            assert!(type_name.ends_with("Who"), "conformance: G1: {type_name}");
            reason
        }
        other => panic!("conformance: G1: t{n}: {other:?}"),
    };
    assert!(
        reason(4).contains("has no name"),
        "conformance: G1: {}",
        reason(4)
    );
    assert!(reason(5).contains("named `x` in one graph and `y` in another"));
    assert!(reason(9).contains("is not a thread of the run"));
    // P2: the lookalike is read as a thread identity
    assert!(matches!(
        encode_generic(&Val::new(lookalike::ThreadId { opaque_id: 99 }), &names),
        Err(ExportError::Thread { .. })
    ));
    assert_eq!(
        encode_generic(&Val::new(lookalike::ThreadId { opaque_id: 3 }), &names).unwrap(),
        r#""c0""#,
        "conformance: G1: P2's undetectable case"
    );

    // (b) the F41 shape
    let spec = who_program(|| None, |me, _| Who(me));
    let imp = who_program(
        || {
            let _ = thread::spawn(|| {});
            None
        },
        |me, _| Who(me),
    );
    let cc = small_cc(&["a", "b"], ConsType::FIFO);
    let typed = crate::conformance::stateful::run_with(&cc, &imp, &spec, false);
    assert!(
        typed.counters.reports > 0,
        "conformance: G1: pin: the raw ids must differ (F41 shape)"
    );
    let dir = scratch("g1-t6");
    let (ps, pi) = (dir.join("s.jsonl"), dir.join("i.jsonl"));
    let (s2, i2) = (spec.clone(), imp.clone());
    export(&cc, move || s2(), &header("t6s"), &ps).expect("conformance: G1: (b) spec");
    export(&cc, move || i2(), &header("t6i"), &pi).expect("conformance: G1: (b) impl");
    let (_, ls) = read_jsonl(&ps);
    let (_, li) = read_jsonl(&pi);
    assert_eq!(ls, li, "conformance: G1: the F41 shape exports equal bodies");
    assert_eq!(ls.len(), 1);
    assert!(
        ls[0].contains(r#"{"s":{"t":"Who","f":["a"]}}"#),
        "conformance: G1: {}",
        ls[0]
    );
    assert!(matches!(join_ok(&ps, &pi).verdict, Verdict::Conforms));

    // (c) one id, two names
    let conflict = who_program(
        || {
            let nm = if crate::nondet() { "x" } else { "y" };
            Some(named(nm, || {}).thread().id())
        },
        |_, extra| Who(extra.unwrap()),
    );
    // (d) an unnamed thread
    let unnamed = who_program(
        || Some(thread::spawn(|| {}).thread().id()),
        |_, extra| Who(extra.unwrap()),
    );
    // (e) an id absent from the run
    let absent = who_program(|| None, |_, _| Who(tid(99)));
    for (what, p, want) in [
        ("(c)", conflict, "in one graph and"),
        ("(d)", unnamed, "has no name"),
        ("(e)", absent, "t99 is not a thread of the run"),
    ] {
        let path = dir.join("r.jsonl");
        let r = export(&cc, move || p(), &header("t6"), &path);
        match r {
            Err(ExportError::Thread { reason, .. }) => {
                assert!(reason.contains(want), "conformance: G1: {what}: {reason}")
            }
            other => panic!("conformance: G1: {what}: {other:?}"),
        }
        assert!(!path.exists(), "conformance: G1: {what}: a file after a refusal");
    }
}
// --------------------------------------------------------- preconditions --

#[derive(Clone, Debug, PartialEq)]
struct GMaps {
    m: HashMap<u8, u8>,
    s: HashSet<u8>,
}
/// Distinct values (by `PartialEq`) that render alike (P3a).
#[derive(Clone, PartialEq)]
struct Alike(u8);
impl std::fmt::Debug for Alike {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let _ = self.0;
        f.write_str("Alike")
    }
}
/// Equal values (by `PartialEq`, which ignores `b`) that render differently
/// (P3b).
#[derive(Clone, Debug)]
struct Loose {
    a: u8,
    b: u8,
}
impl PartialEq for Loose {
    fn eq(&self, o: &Self) -> bool {
        self.a == o.a
    }
}
/// `a` sends `make(nondet())` to `b`.
fn choice_program<M: crate::msg::Message + Clone + 'static>(make: fn(bool) -> M) -> Entry {
    Arc::new(move || {
        let b = named("b", || {
            let _: M = crate::recv_msg_block();
        });
        let tb = b.thread().id();
        named("a", move || crate::send_msg(tb, make(crate::nondet())));
    })
}
/// **G-T-P** (G1-1 P1–P3): P1, a nested empty map encodes as `[]` (the stated
/// consequence); P2 in G-T6; P3a, two distinct values rendering alike refuse
/// the export (`Collision`); P3b, a `PartialEq` that ignores a rendered field
/// makes the line depend on which branch Must explores first (the stated
/// consequence). Failing direction: MU16 (the `Collision` check removed).
#[test]
fn g1_tp_the_preconditions() {
    // P1: an empty `{}` is a set only where the message type's declared shape
    // says so. Undeclared: refused; declared with a map: refused as a map;
    // declared with only a set: `[]`. The declared types are local to this test.
    assert_eq!(
        refusal(Val::new(GMaps { m: HashMap::new(), s: HashSet::new() })),
        "refused: an empty `{}` whose type is not declared a set (an empty set and an empty map \
         print alike: derive `SummaryShape` for the message type and call \
         `traceforge::conformance::declare`)"
    );
    #[derive(Clone, Debug, PartialEq, crate::conformance::SummaryShape)]
    struct GMapsDeclared {
        m: HashMap<u8, u8>,
        s: HashSet<u8>,
    }
    #[derive(Clone, Debug, PartialEq, crate::conformance::SummaryShape)]
    struct GSetDeclared {
        s: HashSet<u8>,
    }
    crate::conformance::declare::<GMapsDeclared>();
    crate::conformance::declare::<GSetDeclared>();
    assert_eq!(
        refusal(Val::new(GMapsDeclared { m: HashMap::new(), s: HashSet::new() })),
        "refused: a map"
    );
    assert_eq!(gen_ok(GSetDeclared { s: HashSet::new() }), r#"{"t":"GSetDeclared","f":[[]]}"#);
    let cc = small_cc(&["a", "b"], ConsType::FIFO);
    let dir = scratch("g1-tp");
    // P3a
    let path = dir.join("c.jsonl");
    let p = choice_program(|c| Alike(if c { 1 } else { 2 }));
    match export(&cc, move || p(), &header("p3a"), &path) {
        Err(ExportError::Collision { line }) => {
            assert!(line.contains("Alike"), "conformance: G1: {line}")
        }
        other => panic!("conformance: G1: P3a: {other:?}"),
    }
    assert!(!path.exists(), "conformance: G1: P3a: a file after a refusal");
    // P3b
    let (p1, p2) = (dir.join("l1.jsonl"), dir.join("l2.jsonl"));
    let a = choice_program(|c| Loose { a: 1, b: if c { 1 } else { 2 } });
    let b = choice_program(|c| Loose { a: 1, b: if c { 2 } else { 1 } });
    let s1 = export(&cc, move || a(), &header("p3b"), &p1).expect("conformance: G1: P3b");
    let s2 = export(&cc, move || b(), &header("p3b"), &p2).expect("conformance: G1: P3b");
    assert_eq!((s1.lines, s2.lines, s1.spec_graphs, s2.spec_graphs), (1, 1, 2, 2));
    let (_, l1) = read_jsonl(&p1);
    let (_, l2) = read_jsonl(&p2);
    assert_ne!(
        l1, l2,
        "conformance: G1: P3b: the representative follows the exploration order"
    );
    note!("G-T-P\tP3b\t{}\t{}", l1[0], l2[0]);
}
// ------------------------------------------------------- the shared main --

#[derive(Clone, Debug, PartialEq)]
enum PcMsg {
    Item(i32),
}
/// The template's program (producer–consumer, CIVL): the specification's
/// channel is FIFO by construction, the implementation's takes the run's model.
fn pc(k: usize, fifo_by_construction: bool) {
    let (tx, rx) = if fifo_by_construction {
        crate::channel::Builder::<PcMsg>::new()
            .with_comm(crate::loc::CommunicationModel::LocalOrder)
            .build()
    } else {
        crate::channel::Builder::<PcMsg>::new().build()
    };
    let c = named("consumer", move || {
        for _ in 0..=k {
            let PcMsg::Item(x) = rx.recv_msg_block();
            if x == 0 {
                return;
            }
        }
    });
    let p = named("producer", move || {
        for x in 1..=k as i32 {
            if crate::nondet() {
                tx.send_msg(PcMsg::Item(x));
            } else {
                tx.send_msg(PcMsg::Item(0));
                return;
            }
        }
        tx.send_msg(PcMsg::Item(0));
    });
    c.join().unwrap();
    p.join().unwrap();
}
fn cli(p: &Program, args: &[&str]) -> (String, u8) {
    let a: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    // `B` (MEAS-0): `run_cli`'s text ends with the measurement block; these
    // tests compare the subcommand's own text, before it.
    let (text, code) = run_cli(p, &a);
    (split_block(&text).0, code)
}
/// **G-T7** (G1-5): the shared main through `run_cli` on the template's
/// program. Failing directions: MU17 (the program's arguments not passed),
/// MU18 (`stateful` above one thread stays Stateful).
#[test]
fn g1_t7_the_shared_main() {
    let k_of = |a: &[String]| -> usize { a.first().and_then(|s| s.parse().ok()).unwrap_or(2) };
    let spec = move |a: &[String]| -> Entry {
        let k = k_of(a);
        Arc::new(move || pc(k, true))
    };
    let imp = move |a: &[String]| -> Entry {
        let k = k_of(a);
        Arc::new(move || pc(k, false))
    };
    let p = Program {
        visible: &|_| vec!["consumer".to_owned(), "producer".to_owned()],
        spec: &spec,
        imp: &imp,
    };
    assert_eq!(cli(&p, &["count", "spec", "1"]), ("execs=2 blocked=0\n".to_owned(), 0));
    assert_eq!(cli(&p, &["count", "spec", "3"]), ("execs=4 blocked=0\n".to_owned(), 0));
    assert_eq!(
        cli(&p, &["count", "impl", "--model", "bag", "2"]),
        ("execs=8 blocked=0\n".to_owned(), 0)
    );
    let dir = scratch("g1-t7");
    let f = dir.join("s.jsonl");
    let fs = f.to_string_lossy().into_owned();
    assert_eq!(
        cli(&p, &["export", "spec", "--out", &fs, "2"]),
        (format!("exported: 3 lines from 3 graphs to {fs}\n"), 0)
    );
    let (head, lines) = read_jsonl(&f);
    assert_eq!(head["program"], "program:spec");
    assert_eq!(head["size"], "2");
    assert_eq!(head["model"], "p2p");
    assert_eq!(visible_of(&head), vec!["consumer", "producer"]);
    assert_eq!(lines.len(), 3);
    for (args, text) in [
        (vec!["conf", "2"], "(thm:stateful), and both"),
        (vec!["conf", "--threads", "2", "2"], "(thm:stateful, the partitioned form)"),
        (vec!["conf", "--engine", "stateless", "2"], "a sweep (thm:cfirst)"),
        (
            vec!["conf", "--engine", "stateless", "--threads", "2", "2"],
            "(thm:cfirst, the partitioned form)",
        ),
    ] {
        let (out, code) = cli(&p, &args);
        assert_eq!(code, 0, "conformance: G1: {args:?}: {out}");
        assert!(out.contains(text), "conformance: G1: {args:?} lacks `{text}`: {out}");
    }
    let (out, code) = cli(&p, &["conf", "--model", "bag", "2"]);
    assert_eq!(code, 1, "conformance: G1: bag reports: {out}");
    // `C` implements `online`: with no `--spec` it is a usage error (exit 2).
    let (out, code) = cli(&p, &["online"]);
    assert!(
        code == 2 && out.contains("online needs --spec") && out.contains("usage:"),
        "conformance: G1: {out}"
    );
    let (out, code) = cli(&p, &["frob"]);
    assert!(code == 2 && out.contains("usage:"), "conformance: G1: {out}");
}
/// `k` clients `c0 … c{k-1}`, each sending `Item(i)` to an invisible server `s`
/// that receives all `k`: the visible set depends on the program's argument.
fn clients(k: usize) {
    let srv = named("s", move || {
        for _ in 0..k {
            let _: PcMsg = crate::recv_msg_block();
        }
    });
    let ts = srv.thread().id();
    for i in 0..k {
        named(&format!("c{i}"), move || crate::send_msg(ts, PcMsg::Item(i as i32)));
    }
}
/// **G-T7b** (G1-5, `Program.visible` from the arguments; H's Q1): a program
/// whose visible set is `c0 … c{k-1}`, run by `run_cli` at k = 1 and k = 2.
/// Expected by hand: k = 1, one graph and one line over `["c0"]`; k = 2, the
/// server's two receive orders give two graphs whose summaries are equal (the
/// two clients' sends are porf-unrelated and only the clients are visible),
/// so one line over `["c0","c1"]`; `count` gives `execs=1` and `execs=2`; `conf`
/// conforms at both sizes. Failing direction: MU21 (the visible set computed
/// from no arguments: at k = 1 the run declares `c1`, which is never spawned).
#[test]
fn g1_t7b_a_visible_set_from_the_arguments() {
    let k_of = |a: &[String]| -> usize { a.first().and_then(|s| s.parse().ok()).unwrap_or(2) };
    let vis = move |a: &[String]| -> Vec<String> { (0..k_of(a)).map(|i| format!("c{i}")).collect() };
    let side = move |a: &[String]| -> Entry {
        let k = k_of(a);
        Arc::new(move || clients(k))
    };
    let p = Program {
        visible: &vis,
        spec: &side,
        imp: &side,
    };
    let dir = scratch("g1-t7b");
    for (k, names, graphs) in [("1", vec!["c0"], 1), ("2", vec!["c0", "c1"], 2)] {
        assert_eq!(
            cli(&p, &["count", "spec", k]),
            (format!("execs={graphs} blocked=0\n"), 0),
            "conformance: G1: count at k = {k}"
        );
        let f = dir.join(format!("k{k}.jsonl"));
        let fs = f.to_string_lossy().into_owned();
        assert_eq!(
            cli(&p, &["export", "spec", "--out", &fs, k]),
            (format!("exported: 1 lines from {graphs} graphs to {fs}\n"), 0),
            "conformance: G1: export at k = {k}"
        );
        let (head, lines) = read_jsonl(&f);
        assert_eq!(visible_of(&head), names, "conformance: G1: visible at k = {k}");
        assert_eq!(lines.len(), 1);
        let (out, code) = cli(&p, &["conf", k]);
        assert_eq!(code, 0, "conformance: G1: conf at k = {k}: {out}");
    }
}
/// `a` asserts `!(x && y)` over two `nondet()`s: one execution in four fails.
fn asserting_pair() {
    named("a", || {
        let x = crate::nondet();
        let y = crate::nondet();
        crate::assert(!(x && y));
    });
}
/// **G-T7c** (G1-5, `count` past an assertion failure; H's Q12, the owner's G3):
/// `count` explores past a failed assertion as the plain-Must baseline does, so
/// on `asserting_pair` it reports what `crate::verify` with
/// `keep_going_after_error = true` reports on the same program: all four
/// executions (derived as `execs=3 blocked=1`; measured `execs=4 blocked=0` —
/// Must counts the execution that ends on its failed assertion as finished, so
/// the test pins the total, four, and the equality). Failing direction: MU22
/// (`count` without the setting: the failed assertion panics the run).
#[test]
fn g1_t7c_count_explores_past_a_failure() {
    let entry = |_: &[String]| -> Entry { Arc::new(asserting_pair) };
    let p = Program {
        visible: &|_| vec!["a".to_owned()],
        spec: &entry,
        imp: &entry,
    };
    let reference = crate::verify(
        Config::builder()
            .with_cons_type(ConsType::FIFO)
            .with_keep_going_after_error(true)
            .with_verbose(0)
            .build(),
        asserting_pair,
    );
    assert_eq!(
        reference.execs + reference.block,
        4,
        "conformance: G1: the reference explores all four executions"
    );
    for side in ["spec", "impl"] {
        assert_eq!(
            cli(&p, &["count", side]),
            (
                format!("execs={} blocked={}\n", reference.execs, reference.block),
                0
            ),
            "conformance: G1: count {side} past the failure"
        );
    }
}
/// **G-T8** (G1-4): the models. Failing direction: MU19 (Bag → `p2p`).
#[test]
#[allow(deprecated)]
fn g1_t8_the_models() {
    assert_eq!(model_name(ConsType::FIFO), Ok("p2p"));
    assert_eq!(model_name(ConsType::Bag), Ok("asyn"));
    assert_eq!(model_name(ConsType::Causal), Ok("cd"));
    assert_eq!(model_name(ConsType::CD), Ok("cd"));
    for c in [ConsType::MO, ConsType::WB, ConsType::Mailbox] {
        assert!(
            matches!(model_name(c), Err(ExportError::Model(_))),
            "conformance: G1: {c:?} has no model"
        );
    }
}
// ------------------------------------------------------------ the reader --

/// A line over `a`, `b`: `a` sends the value, `b` receives it.
fn vline(v: &str) -> String {
    format!(
        r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{{"s":{v}}}],"b":[{{"r":{v}}}]}},"counts":[0,1]}}"#
    )
}
#[derive(Clone, Debug, PartialEq)]
struct Note {
    s: String,
    b: bool,
    l: Vec<u8>,
}
/// **G-T9** (G1-2): the reader accepts strings (in `serde_json`'s escaping),
/// booleans and lists; the generic writer's lines are already in the reader's
/// normal form; floats, `null` and other objects stay invalid. Failing
/// directions: MR1 (the reader renders a string with Rust's escaping), MR2 (the
/// reader refuses lists again).
#[test]
fn g1_t9_the_readers_extension() {
    let names = ["a".to_owned(), "b".to_owned()];
    let n = |v: &str| normal_line(&vline(v), &names);
    assert_eq!(n(r#""é""#), n(r#""é""#));
    assert_eq!(n(r#""é""#).unwrap(), vline(r#""é""#));
    assert_eq!(n(r#""a\"b\\c\n\u0001""#).unwrap(), vline(r#""a\"b\\c\n\u0001""#));
    assert_eq!(n("true").unwrap(), vline("true"));
    // The reader accepts only the writers' compact form: whitespace inside a value is refused,
    // the compact spelling is its own normal form.
    let spaced = n("[ [1, 2] , [] ]").unwrap_err();
    assert!(spaced.starts_with("the line is not in the form the writers emit"), "conformance: G1: {spaced}");
    assert_eq!(n("[[1,2],[]]").unwrap(), vline("[[1,2],[]]"));
    for bad in ["1.5", "[null]", r#"{"x":1}"#] {
        let e = n(bad).unwrap_err();
        assert!(e.contains("invalid in format version 1"), "conformance: G1: {bad}: {e}");
    }
    let dir = scratch("g1-t9");
    let s = file(&dir, "s.jsonl", AB, &[vline(r#""é""#)]);
    let i = file(&dir, "i.jsonl", AB, &[vline(r#""é""#)]);
    assert!(matches!(join_ok(&s, &i).verdict, Verdict::Conforms));
    // the generic writer's lines are normal
    let cc = small_cc(&["a", "b"], ConsType::FIFO);
    let p = choice_program(|c| {
        if c {
            Note {
                s: "q\"\\\u{1}é\n".to_owned(),
                b: true,
                l: vec![1, 2],
            }
        } else {
            Note {
                s: String::new(),
                b: false,
                l: vec![],
            }
        }
    });
    let path = dir.join("n.jsonl");
    let st = export(&cc, move || p(), &header("t9"), &path).expect("conformance: G1: t9");
    assert_eq!(st.lines, 2);
    let (_, lines) = read_jsonl(&path);
    for l in &lines {
        assert_eq!(normal_line(l, &names).unwrap(), *l, "conformance: G1: normal");
    }
    assert!(lines.iter().any(|l| l.contains(r#""q\"\\\u0001é\n""#)), "{lines:?}");
    assert!(matches!(join_ok(&path, &path).verdict, Verdict::Conforms));
}

// =========================================================================
// H (the tester's; `criteria/H.md` H-2 A1, A2, F, G; `log/dev/H.md` §2.0)
// =========================================================================

#[cfg(feature = "eval")]
use crate::conformance::record::{self, Subject};

/// `cluster/schema8-header.csv` (md5 9ac763f3…, = Daavar's `scripts/`): the 262
/// names in order, unquoted and comma-joined (the record's own header).
#[cfg(feature = "eval")]
const SCHEMA8_HEADER: &str = concat!(
    "key,run_kind,profile,commit,rep,tier,end_class,censor_via,censored,proc_wall_ms,pid,",
    "rss_sampled_hwm_kb,rss_child_hwm_kb,run_dir,diag_keys,diag_bytes_est,family,knobs,k1,k2,",
    "k3,k4,variant,twin_key,cut,inner_order,comm_model,cache,carry,direction,fixture,engine,",
    "selector,stop,gated_mode,policy,memo,budget,precheck,instrumented,cover,flat_calls,",
    "flat_visits,flat_nd_branches,wall_ms,vm_hwm_kb_before,vm_hwm_kb_after,tainted_at_start,",
    "stack_mib,reports,exhaustions,diagnostics,end,skipped_gates,inert_gates,seed,spec_error,",
    "outer_graphs(execs+block),gate_invocations,gate_skipped_inert,gate_skipped_replay,",
    "gate_skipped_pruned,gate_skipped_disabled,gate_skipped_aborted,cover_calls,",
    "cover_exhaustions,rebuilds_taken,rebuilds_skipped_initial_seed,",
    "rebuilds_skipped_exhausted_seed,spec_visit_calls,spec_visit_calls_extend,",
    "spec_visit_calls_rebuild,memo_hits,per_cover,distinct_keys_run_wide,",
    "f63_distinct_run_wide,explored_complete_keys,report_keys,max_paper_events_per_execution,",
    "paper_events_at_first_report,executions,engine_wall_time_ms,per_cover_detail,impl_end,",
    "spec_end,spec_errors,impl_notes,max_paper_events,kept_impl_graphs,kept_spec_graphs,",
    "spec_graphs,impl_graphs,sig_key_buckets,signatures,orders_held,lookups,",
    "lookups_signature_miss,lookups_containment_tested,lookups_succeeded,",
    "lookups_failed_after_tests,containment_tests,counter_reports,spec_wall_time_ms,",
    "impl_wall_time_ms,cut_reports_list,aborted,witness_cache_len,sweep_ends,",
    "paper_events_at_first_report(grid),cache_probes,cache_hits,cache_tests,sweeps,",
    "sweeps_successful,sweeps_failing,sweeps_aborted,sweep_sizes,sweep_graphs,",
    "sweep_graphs_max,witnesses,admissions,evictions,readmissions,wall_ms_at_first_report,",
    "vmhwm_kb_at_first_report,witness_duplicates,cut_reports,precheck_ran,",
    "precheck_wall_time_ms,outer_wall_time_ms,sweep_wall_time_ms,reports_at_gates,",
    "reports_at_completion,abort_gate_at,first_failure_mode,gates,gates_inert,",
    "gates_skipped_replay,gates_skipped_certified,gates_declined,c1_tests_carried,",
    "carried_hits,c1_tests_cache,gate_cache_hits,c1_tests_sweep,gate_sweeps,",
    "gate_sweeps_successful,gate_sweeps_failing,gate_sweeps_budgeted,gate_sweeps_aborted,",
    "gate_sweep_sizes,certificates_set,certificate_resets,states_pushed,",
    "certified_states_revisited,reports_certified,reports_by_completion_test,",
    "completion_probes,completion_cache_hits,completion_cache_tests,completion_sweeps,",
    "completion_sweeps_successful,completion_sweeps_failing,completion_sweeps_aborted,",
    "completion_sweep_sizes,verdict,notes,rendered_engine,spec_errfree,communication_flat,",
    "thread_flat,spec_graphs_scanned,first_invisible,refused_at,payload,cap_ms,",
    "flat_source_branches,flat_source_recursions,flat_send_kills,flat_slot_kills,",
    "flat_source_kills,flat_done_kills,flat_witnesses,flat_max_depth,flat_wall_time_ms,",
    "impl_distinct_summaries,index_kind,impl_phase_wall_ms,antichain_effective,entries,",
    "buckets,bucket_max,admitted,duplicates,antichain_dropped_new,antichain_dropped_old,",
    "insert_tests,summary_bytes,sig_bytes_est,signatures_seen,sig_tests,sig_aliases,",
    "coordinates_compared,inverted_used,inverted_words,trie_nodes_visited,memo_on,",
    "memo_entries,memo_clears,threads,flush_entries,iterations_until_split,warmup,",
    "state_batch_size,freeze_wall_time_ms,spec_vmhwm_kb,freeze_vmhwm_kb,impl_vmhwm_kb,",
    "vmhwm_kb_max,phase_peaks,vm_peak_kb,spec_complete,spec_blocked,impl_complete,",
    "impl_blocked,spec_tasks,impl_tasks,spec_tasks_nonempty,impl_tasks_nonempty,spec_flushes,",
    "impl_flushes,spec_merge_lock_held_ms,spec_merge_lock_wait_ms,impl_merge_lock_held_ms,",
    "impl_merge_lock_wait_ms,spec_flush_entries,spec_worker_duplicates,spec_merge_duplicates,",
    "impl_seen_flush_entries,impl_seen_worker_duplicates,exact_hits,uncovered_distinct,",
    "uncovered_multiplicity,uncovered_flush_entries,uncovered_worker_duplicates,",
    "uncovered_merge_duplicates,stopped_early,uncovered_at_stop,spawned_at_stop,",
    "redundant_sweeps,unadmitted_after_cancel,unprobed_after_cancel,signature_syncs,",
    "admission_lock_held_ms,admission_lock_wait_ms,sweeps_in_warmup,sweeps_in_root_loop,",
    "sweeps_in_tasks,sweeps_abandoned,watch_probes,cpu_user_ms,cpu_sys_ms",
);

/// **H A1** (H-2 A): the library's header is schema 8's, 262 names in order.
/// Failing direction: MA1 (two header columns swapped, a scratch mutant).
#[test]
#[cfg(feature = "eval")]
fn h_a1_the_header_is_schema_8s() {
    let want: Vec<&str> = SCHEMA8_HEADER.split(',').collect();
    assert_eq!(want.len(), 262, "conformance: H: the embedded header");
    let got = record::header();
    assert_eq!(got.len(), 262, "conformance: H: the library header's length");
    assert_eq!(got, want, "conformance: H: the library header");
    assert_eq!(record::SCHEMA_VERSION, 8, "conformance: H: schema 8");
}

/// The 14 label forms of the cluster's smoke rows (`cluster/smoke.rows`).
#[cfg(feature = "eval")]
const SMOKE_LABELS: [&str; 14] = [
    "Stateful/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set",
    "SverifyP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=1",
    "SverifyP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=16",
    "SverifyP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=32",
    "CompleteFirst/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set",
    "CFirstP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=1",
    "CFirstP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=16",
    "SverifyP/Plain/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set/threads=64",
    "CompleteFirst/Plain/stop=true/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/w=inf/quiet=false/index=set",
    "Gated/Ltr/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep",
    "Enumerator/Ltr/stop=false/Exhaustive/Always/memo=true/Unlimited/precheck=false/instr=false/cut=false/cover=Sweep",
    "Explore/Ltr/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep",
    "ExploreP/Ltr/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/threads=1",
    "ExploreP/Ltr/stop=false/Exhaustive/Always/memo=false/Default/precheck=false/instr=false/cut=false/cover=Sweep/threads=16",
];

/// **H A2** (H-2 A): each of the 14 label forms parses and prints itself; two
/// misspelled forms are refused. Failing direction: MA2 (the printer drops
/// `/threads=`, a scratch mutant).
#[test]
#[cfg(feature = "eval")]
fn h_a2_the_14_label_forms_round_trip() {
    let distinct: BTreeSet<&str> = SMOKE_LABELS.iter().copied().collect();
    assert_eq!(distinct.len(), 14, "conformance: H: 14 distinct forms");
    for l in SMOKE_LABELS {
        let c = record::parse_label(l)
            .unwrap_or_else(|| panic!("conformance: H: `{l}` does not parse"));
        assert_eq!(c.label(), l, "conformance: H: the label prints itself");
    }
    let bad_stop = SMOKE_LABELS[0].replace("stop=false", "stop=maybe");
    let bad_threads = SMOKE_LABELS[1].replace("threads=1", "threads=x");
    for bad in [bad_stop, bad_threads] {
        assert!(
            record::parse_label(&bad).is_none(),
            "conformance: H: `{bad}` must be refused"
        );
    }
}

#[derive(Clone, Debug, PartialEq)]
#[cfg(feature = "eval")]
enum FMsg {
    V(i32),
}

/// `a` sends `V(x)` to `b`, `x` one of `values` chosen by `nondet()`; `b`
/// receives it (a pair that is no benchmark: H-2 F).
#[cfg(feature = "eval")]
fn f_program(values: [i32; 2]) -> Entry {
    Arc::new(move || {
        let b = named("b", || {
            let _: FMsg = crate::recv_msg_block();
        });
        let tb = b.thread().id();
        named("a", move || {
            let x = if crate::nondet() { values[0] } else { values[1] };
            crate::send_msg(tb, FMsg::V(x));
        });
    })
}

/// The subject of an F row: FIFO, seed 0, visible `a`, `b`; the specification
/// sends {1, 2}, the implementation `imp`.
#[cfg(feature = "eval")]
fn f_subject(name: &str, imp: [i32; 2]) -> Subject {
    Subject {
        name: name.to_owned(),
        config: Config::builder()
            .with_cons_type(ConsType::FIFO)
            .with_seed(0)
            .build(),
        visible: vec!["a".to_owned(), "b".to_owned()],
        implementation: f_program(imp),
        specification: f_program([1, 2]),
    }
}

/// A row's `EVAL_ROW` JSON with the smoke rows' fields and the given label.
#[cfg(feature = "eval")]
fn f_json(name: &str, label: &str) -> String {
    format!(
        r#"{{"fixture":"{name}","label":"{label}","rep":0,"tier":{{"name":"c1h","wall_ms":3600000,"mem_kb":262144000}},"run_kind":"timed","family":"f","knobs":"","k":[null,null,null,null],"variant":"conforming","twin_key":""}}"#
    )
}

/// An all-quoted RFC 4180 record (the sentinel stripped), split into cells.
#[cfg(feature = "eval")]
pub(super) fn record_cells(line: &str) -> Vec<String> {
    let body = line
        .strip_prefix(record::SENTINEL)
        .unwrap_or_else(|| panic!("conformance: H: no sentinel in {line}"))
        .trim_end_matches('\n');
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut chars = body.chars().peekable();
    let mut quoted = false;
    while let Some(c) = chars.next() {
        match (quoted, c) {
            (false, '"') => quoted = true,
            (true, '"') if chars.peek() == Some(&'"') => {
                chars.next();
                cur.push('"');
            }
            (true, '"') => quoted = false,
            (false, ',') => cells.push(std::mem::take(&mut cur)),
            (_, c) => cur.push(c),
        }
    }
    cells.push(cur);
    cells
}

/// One F row: the record by header name.
#[cfg(feature = "eval")]
fn f_row(name: &str, label: &str, imp: [i32; 2]) -> HashMap<String, String> {
    let lines = record::run_row(&f_json(name, label), "F", |n| f_subject(n, imp))
        .unwrap_or_else(|e| panic!("conformance: H: F: {label}: refused: {e}"));
    let cells = record_cells(&lines.record);
    let header = record::header();
    assert_eq!(cells.len(), header.len(), "conformance: H: F: 262 cells");
    header
        .iter()
        .map(|h| (*h).to_owned())
        .zip(cells)
        .collect()
}

/// The F row of `rows` whose label starts with `prefix`, has `stop=false` and,
/// if given, ends with `/threads=<threads>`.
#[cfg(feature = "eval")]
fn f_by<'a>(
    rows: &'a [(String, HashMap<String, String>)],
    prefix: &str,
    threads: Option<&str>,
) -> &'a HashMap<String, String> {
    &rows
        .iter()
        .find(|(l, _)| {
            l.starts_with(prefix)
                && l.contains("stop=false")
                && threads.is_none_or(|t| l.ends_with(&format!("/threads={t}")))
        })
        .unwrap_or_else(|| panic!("conformance: H: F: no {prefix} row"))
        .1
}

/// H-1's core list (the cells compared across engines in F where both fill them).
#[cfg(feature = "eval")]
const CORE: [&str; 18] = [
    "verdict",
    "end_class",
    "end",
    "spec_end",
    "impl_end",
    "reports",
    "spec_errors",
    "executions",
    "spec_graphs",
    "impl_graphs",
    "spec_complete",
    "spec_blocked",
    "impl_complete",
    "impl_blocked",
    "impl_distinct_summaries",
    "uncovered_distinct",
    "signatures",
    "orders_held",
];

/// **H F** (H-2 F, generic engine gating, default build): a conforming and a
/// violating inline pair under the 14 label forms and SverifyP/CFirstP at two
/// threads. Every row ends `ok`; every conformance engine reports 0 on the
/// conforming pair and more than 0 on the violating one; SverifyP at t = 1, 2
/// equals Stateful, and CFirstP at t = 1, 2 equals CompleteFirst, on every core
/// cell both fill (at least 4 per comparison); ExploreP t1's split equals
/// `count`. Failing direction: a CFirstP label with the selector `Ltr` is
/// refused with no record.
#[test]
#[cfg(feature = "eval")]
fn h_f_generic_engine_gating() {
    let mut labels: Vec<String> = SMOKE_LABELS.iter().map(|s| (*s).to_owned()).collect();
    labels.push(SMOKE_LABELS[1].replace("threads=1", "threads=2"));
    labels.push(SMOKE_LABELS[5].replace("threads=1", "threads=2"));
    let mut compared = 0;
    for (pair, imp, violates) in [("f-conf", [1, 2], false), ("f-viol", [1, 3], true)] {
        let rows: Vec<(String, HashMap<String, String>)> = labels
            .iter()
            .map(|l| (l.clone(), f_row(pair, l, imp)))
            .collect();
        for (l, r) in &rows {
            assert_eq!(r["end_class"], "ok", "conformance: H: F: {pair} {l}: {r:?}");
            assert_eq!(r["fixture"], pair, "conformance: H: F: the opaque name");
            let engine = l.split('/').next().unwrap();
            if !matches!(engine, "Explore" | "ExploreP") {
                let reports: u64 = r["reports"]
                    .parse()
                    .unwrap_or_else(|_| panic!("conformance: H: F: {pair} {l}: reports"));
                assert_eq!(
                    reports > 0,
                    violates,
                    "conformance: H: F: {pair} {l}: reports {reports}"
                );
            }
        }
        for (base, par) in [("Stateful/", "SverifyP/"), ("CompleteFirst/", "CFirstP/")] {
            for t in ["1", "2"] {
                let (a, b) = (f_by(&rows, base, None), f_by(&rows, par, Some(t)));
                let mut both = 0;
                for c in CORE {
                    if !a[c].is_empty() && !b[c].is_empty() {
                        assert_eq!(
                            a[c], b[c],
                            "conformance: H: F: {pair}: {base} vs {par} t{t}: `{c}`"
                        );
                        both += 1;
                    }
                }
                assert!(
                    both >= 4,
                    "conformance: H: F: {pair}: {base} vs {par} t{t}: only {both} core cells"
                );
                compared += both;
            }
        }
        // ExploreP t1's split against `count`
        let xp = f_by(&rows, "ExploreP/", Some("1"));
        let imp_entry = move |_: &[String]| -> Entry { f_program(imp) };
        let spec_entry = |_: &[String]| -> Entry { f_program([1, 2]) };
        let p = Program {
            visible: &|_| vec!["a".to_owned(), "b".to_owned()],
            spec: &spec_entry,
            imp: &imp_entry,
        };
        for side in ["spec", "impl"] {
            let (out, code) = run_cli(&p, &["count".to_owned(), side.to_owned()]);
            // `B`: the text before the measurement block.
            let out = split_block(&out).0;
            assert_eq!(code, 0, "conformance: H: F: count {side}");
            let want = format!(
                "execs={} blocked={}\n",
                xp[&format!("{side}_complete")],
                xp[&format!("{side}_blocked")]
            );
            assert_eq!(out, want, "conformance: H: F: {pair}: ExploreP t1 vs count {side}");
        }
    }
    assert!(compared >= 32, "conformance: H: F: {compared} core cells compared");
    // the refusal: a CFirstP row with a legacy selector field
    let legacy = SMOKE_LABELS[5].replace("CFirstP/Plain/", "CFirstP/Ltr/");
    assert!(
        record::run_row(&f_json("f-legacy", &legacy), "F", |n| f_subject(n, [1, 2])).is_err(),
        "conformance: H: F: `{legacy}` must be refused"
    );
}

/// `b` receives twice; `a` sends `V(1)` and, by `nondet()`, `V(2)`: one graph
/// ends with `b` blocked on its second receive.
#[cfg(feature = "eval")]
fn h_blocked_program() -> Entry {
    Arc::new(|| {
        let b = named("b", || {
            let _: FMsg = crate::recv_msg_block();
            let _: FMsg = crate::recv_msg_block();
        });
        let tb = b.thread().id();
        named("a", move || {
            crate::send_msg(tb, FMsg::V(1));
            if crate::nondet() {
                crate::send_msg(tb, FMsg::V(2));
            }
        });
    })
}

/// **H B's `spec_blocked` control input** (H-1 rev 1.4; ignored): a SverifyP
/// row at two threads of an inline program whose specification has a blocked
/// graph; its record is written to `H_B_OUT` for the comparison's control, and
/// `spec_blocked > 0` is asserted. A no-op without `H_B_OUT`.
#[test]
#[ignore]
#[cfg(feature = "eval")]
fn h_b_blocked_spec_record() {
    let Some(out) = std::env::var_os("H_B_OUT") else {
        return;
    };
    let label = SMOKE_LABELS[1].replace("threads=1", "threads=2");
    let lines = record::run_row(&f_json("h-blocked-spec", &label), "H_COMMIT_PENDING", |n| {
        Subject {
            name: n.to_owned(),
            config: Config::builder()
                .with_cons_type(ConsType::FIFO)
                .with_seed(0)
                .build(),
            visible: vec!["a".to_owned(), "b".to_owned()],
            implementation: h_blocked_program(),
            specification: h_blocked_program(),
        }
    })
    .unwrap_or_else(|e| panic!("conformance: H: B: refused: {e}"));
    let cells = record_cells(&lines.record);
    let header = record::header();
    let i = header.iter().position(|h| *h == "spec_blocked").unwrap();
    let blocked: u64 = cells[i]
        .parse()
        .unwrap_or_else(|_| panic!("conformance: H: B: spec_blocked `{}`", cells[i]));
    assert!(blocked > 0, "conformance: H: B: no blocked specification graph");
    std::fs::write(out, &lines.record).unwrap_or_else(|e| panic!("conformance: H: B: {e}"));
}

/// The scan's patterns (derivation §5 G), each written split so that this file
/// does not hit itself.
fn g_patterns() -> Vec<String> {
    let parts: [&[&str]; 35] = [
        &["fixture", "_by_name"],
        &["fixture", "_domain"],
        &["all", "_fixtures"],
        &["_fix", "tures("],
        &["app", "tab_"],
        &["Apptab", "Pair"],
        &["regis", "try("],
        &["struct ", "Fixture"],
        &["Synth", "Point"],
        &["\"ap", "ps/"],
        &["\"syn", "th/"],
        &["\"2p", "c/"],
        &["\"ex:", "naive/"],
        &["\"ev", "al/"],
        &["\"cor", "pus/"],
        &["A3", "Lock"],
        &["A2", "Store"],
        &["a1", "_impl"],
        &["a2", "_pb"],
        &["a2", "_sh"],
        &["a3", "_impl"],
        &["a4", "_impl"],
        &["le", "_impl"],
        &["ring", "_impl"],
        &["share", "_impl"],
        &["commit", "_prog"],
        &["chain", "_prog"],
        &["reset", "_prog"],
        &["width", "_prog"],
        &["A1", "Coord"],
        &["A2", "Pb"],
        &["A3", "Coord"],
        &["A4", "Policy"],
        &["Summary", "Encode"],
        &["a3_a2", "_encoders"],
    ];
    parts.iter().map(|p| p.concat()).collect()
}

/// The source root the scan reads: `H_SCAN_SRC`, or this crate's `src`.
fn g_root() -> PathBuf {
    std::env::var_os("H_SCAN_SRC")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("src"))
}

/// The modules of `conformance/mod.rs` declared under `feature =
/// "fixture-tests"` (read from its `cfg` lines, not listed here).
fn g_flagged(mod_rs: &str) -> BTreeSet<String> {
    let lines: Vec<&str> = mod_rs.lines().collect();
    let mut out = BTreeSet::new();
    for (i, l) in lines.iter().enumerate() {
        let t = l.trim();
        let decl = t
            .strip_prefix("pub(crate) mod ")
            .or_else(|| t.strip_prefix("mod "))
            .and_then(|r| r.strip_suffix(';'));
        let Some(name) = decl else { continue };
        let mut j = i;
        while j > 0 && lines[j - 1].trim().starts_with("#[") {
            j -= 1;
            if lines[j].contains("feature = \"fixture-tests\"") {
                out.insert(name.to_owned());
            }
        }
    }
    out
}

fn g_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("conformance: H: G: {}: {e}", dir.display()))
    {
        let p = e.unwrap().path();
        if p.is_dir() {
            g_rs_files(&p, out);
        } else if p.extension().and_then(|x| x.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

/// The hits of the patterns in one file: (line number, pattern), with the two
/// exemptions (Q16 and the flag's own declarations in `mod.rs`).
fn g_hits(text: &str, is_mod_rs: bool, flagged: &BTreeSet<String>, pats: &[String]) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    for (n, l) in text.lines().enumerate() {
        let t = l.trim();
        if is_mod_rs {
            let decl = t
                .strip_prefix("pub(crate) mod ")
                .or_else(|| t.strip_prefix("mod "))
                .and_then(|r| r.strip_suffix(';'));
            if decl.is_some_and(|d| flagged.contains(d)) {
                continue;
            }
        }
        for p in pats {
            if l.contains(p.as_str()) {
                out.push((n + 1, p.clone()));
            }
        }
    }
    out
}

/// **H G** (H-2 G, the scan): no catalogue identifier, fixture-name literal,
/// family constructor or encoder name in any source the default build reaches
/// — every `src/**.rs` but the modules `mod.rs` declares under
/// `fixture-tests` (`program.rs` and `src/bin` included); upstream `tests/` and
/// `examples/` are outside `src` (Q16), and `naive_d` is not a pattern (Q16).
/// The positive control: the patterns hit `grid.rs`, `eval.rs` and every
/// flagged `*_tests.rs`. Failing directions: `H_SCAN_SRC` on a scratch copy
/// with a fixture name in `program.rs`, or with `mod grid;`'s `cfg` removed.
#[test]
fn h_g_the_scan() {
    let root = g_root();
    let mod_rs = std::fs::read_to_string(root.join("conformance/mod.rs"))
        .unwrap_or_else(|e| panic!("conformance: H: G: mod.rs: {e}"));
    let flagged = g_flagged(&mod_rs);
    for m in ["grid", "eval", "interchange_tests"] {
        assert!(flagged.contains(m), "conformance: H: G: `{m}` is not flagged");
    }
    let pats = g_patterns();
    let mut files = Vec::new();
    g_rs_files(&root, &mut files);
    files.sort();
    let (mut scanned, mut controls, mut bad) = (0, 0, Vec::new());
    for f in &files {
        let rel = f.strip_prefix(&root).unwrap().to_string_lossy().into_owned();
        let stem = f.file_stem().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(f).unwrap();
        let in_conf = rel.starts_with("conformance/");
        let is_flagged = in_conf && flagged.contains(&stem);
        let hits = g_hits(&text, rel == "conformance/mod.rs", &flagged, &pats);
        if is_flagged {
            if stem == "grid" || stem == "eval" || stem.ends_with("_tests") {
                assert!(!hits.is_empty(), "conformance: H: G: the control misses {rel}");
                controls += 1;
            }
        } else {
            scanned += 1;
            for (n, p) in hits {
                bad.push(format!("{rel}:{n}: {p}"));
            }
        }
    }
    assert!(
        bad.is_empty(),
        "conformance: H: G: fixture-specific text in the default build:\n  {}",
        bad.join("\n  ")
    );
    assert!(scanned >= 60, "conformance: H: G: only {scanned} files scanned");
    assert!(
        files.iter().any(|f| f.ends_with("program.rs")) && files.iter().any(|f| f.ends_with("bin/conf-join.rs")),
        "conformance: H: G: program.rs and src/bin are in scope"
    );
    assert_eq!(controls, 16, "conformance: H: G: the positive control's files");
    note!("H-G\tscanned {scanned}\tcontrols {controls}\tpatterns {}", pats.len());
}
// =========================================================================
// feat/cj-dechash (the tester's): decoded values in the value key
// =========================================================================
//
// `DecVal` is hashed by `Sig::value_key`, so a specification whose lines differ
// only in values no longer shares one slot chain per shape. Derived first:
// with `n` signatures of one shape, the old (constant) key makes insertion `i`
// scan `i` slots before creating its own, Σ = n(n−1)/2 `Sig ==` tests for
// the distinct signatures; the new key makes every chain a singleton, so a new
// signature costs 0 and a second order of a held signature costs 1. The join's
// answers must not move: `value_key` only selects the chain.

/// One line over `a`, `b`: `a` sends `sent`, `b` receives `got`, `ab` the
/// count of `a`'s events before `b`'s receive.
fn dv_line(sent: &str, got: &str, ab: u32) -> String {
    format!(
        r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{{"s":{sent}}}],"b":[{{"r":{got}}}]}},"counts":[0,{ab}]}}"#
    )
}
fn dv_acq(k: usize) -> String {
    format!(r#"{{"t":"Acq","f":[{k}]}}"#)
}

/// Added by the tester (feat/cj-dechash). A specification of `N + M` lines
/// read through `read_file`: `N` signatures of one shape that differ only in
/// the value (`Acq(k)`), the first `M` of them with a second order. Inserted
/// into a `SetIndex` as `conf-join` does: `sig_tests` is `M` for the inserts
/// (one hit per second order) and `N + M` for querying every line; the old
/// constant key gave `N(N−1)/2 + M(M+1)/2` and `(N+M)(N+M+1)/2`-scale counts
/// (measured with the change reverted, see the report). Failing direction:
/// DecVal not in the key (counts quadratic), or a key splitting equal
/// signatures (a second order would make a second slot).
#[test]
fn dv_the_index_of_a_decoded_file_is_linear() {
    use crate::conformance::compact::{Covers, SetIndex};
    use crate::conformance::interchange::read_file;
    const N: usize = 3000;
    const M: usize = 1000;
    let dir = scratch("dv-linear");
    let mut lines = Vec::new();
    for k in 0..N {
        lines.push(dv_line(&dv_acq(k), &dv_acq(k), 1));
        if k < M {
            lines.push(dv_line(&dv_acq(k), &dv_acq(k), 0));
        }
    }
    let spec = file(&dir, "spec.jsonl", AB, &lines);
    let s = read_file(&spec).unwrap();
    assert_eq!(s.lines.len(), N + M);
    let mut index = SetIndex::new();
    for (_, _, summary) in &s.lines {
        index.insert(summary);
    }
    let st = index.stats();
    let inserts = st.sig_tests;
    for (_, _, summary) in &s.lines {
        assert!(matches!(index.covers(summary).1, Covers::Found(_)));
    }
    let queries = index.stats().sig_tests - inserts;
    note!("DV-LINEAR N={N} M={M} buckets={} signatures={} entries={} insert_sig_tests={inserts} query_sig_tests={queries}",
        st.buckets, st.signatures, st.entries);
    assert_eq!((st.buckets, st.signatures, st.entries), (1, N, N + M));
    assert_eq!(inserts, M, "conformance: dechash: insert sig_tests");
    assert_eq!(queries, N + M, "conformance: dechash: query sig_tests");
    // The old behaviour's count, N(N−1)/2 for the new slots alone, is far above.
    assert!(inserts + queries < N * (N - 1) / 2 / 100);
    // The same file against itself conforms.
    let r = join_ok(&spec, &spec);
    assert_eq!((r.verdict, r.uncovered.len()), (Verdict::Conforms, 0));
    let _ = std::fs::remove_dir_all(&dir);
}

const DV_HEAD4: &str = concat!(
    r#"{"format":1,"tool":"t","program":"req","size":"2","visible":["a","b","ra","rb"],"#,
    r#""model":"p2p","enumeration":"complete","encoding":1}"#
);
// Four one-event threads, `a` sends X, `b` sends Y, `ra` receives X, `rb`
// receives Y (counts event-major, as `decide_tests`): Σ0 = {a<ra, b<rb},
// Σ1 = Σ0 + {a<rb}, Σ2 = Σ0 + {b<ra}, Σ = all four pairs.
const DV_S0: [u16; 12] = [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0];
const DV_S1: [u16; 12] = [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0];
const DV_S2: [u16; 12] = [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0];
const DV_SALL: [u16; 12] = [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0];

fn dv_line4(x: &str, y: &str, rb: &str, counts: &[u16]) -> String {
    let cs: Vec<String> = counts.iter().map(u16::to_string).collect();
    format!(
        concat!(
            r#"{{"statuses":{{"a":"done","b":"done","ra":"done","rb":"{}"}},"#,
            r#""words":{{"a":[{{"s":{}}}],"b":[{{"s":{}}}],"#,
            r#""ra":[{{"r":{}}}],"rb":[{{"r":{}}}]}},"#,
            r#""counts":[{}]}}"#
        ),
        rb, x, y, x, y, cs.join(",")
    )
}

/// Added by the tester (feat/cj-dechash). A small join whose answers are
/// derived by hand, over a specification with 300 filler signatures of the
/// same shape (so that chains matter): the verdict, the uncovered lines with
/// their classes in file order, and the decide classification, the same on
/// the in-memory join (SetIndex, the changed key), under a constant key (the
/// old behaviour) and on the merge join (no SetIndex). Failing direction: a
/// key that changes slot identity (a covered line reported, or a not-found
/// line reported no-slot).
#[test]
fn dv_conf_join_answers_are_unchanged() {
    use crate::conformance::interchange::{conf_join_decide, conf_join_merge_decide, MissClass};
    let dir = scratch("dv-join");
    let s = |t: &str| format!("\"{t}\"");
    let v = |k: usize| format!(r#"{{"t":"V","f":[{k}]}}"#);
    let mut spec = vec![
        dv_line4(&s("A"), &s("B"), "done", &DV_S1),
        dv_line4(&s("A"), &s("B"), "done", &DV_S2),
        dv_line4(&s("A"), &s("C"), "done", &DV_SALL),
    ];
    for k in 0..300 {
        spec.push(dv_line4(&v(k), &v(k + 1000), "done", &DV_SALL));
    }
    spec.sort_unstable();
    // (line, expected class: None = covered, expected decide outcome word)
    let cases: Vec<(String, Option<MissClass>, &str)> = vec![
        // first request: neither Σ1 nor Σ2 ≤ Σ0, both together cover it
        (dv_line4(&s("A"), &s("B"), "done", &DV_S0), Some(MissClass::NotFound), "false-alarm"),
        (dv_line4(&s("A"), &s("B"), "done", &DV_SALL), None, ""),
        (dv_line4(&s("A"), &s("B"), "done", &DV_S1), None, ""),
        // k = 1, Σ not ≤ Σ1
        (dv_line4(&s("A"), &s("C"), "done", &DV_S1), Some(MissClass::NotFound), "violation"),
        (dv_line4(&s("A"), &s("C"), "done", &DV_SALL), None, ""),
        // values the specification lacks: no slot, k = 0
        (dv_line4(&s("A"), &s("D"), "done", &DV_SALL), Some(MissClass::NoSlot), "violation"),
        (dv_line4(&v(5), &v(1006), "done", &DV_SALL), Some(MissClass::NoSlot), "violation"),
        (dv_line4(&v(5), &v(1005), "done", &DV_SALL), None, ""),
        (dv_line4(&v(299), &v(1299), "done", &DV_SALL), None, ""),
        (dv_line4(&v(5), &v(1005), "done", &DV_S0), Some(MissClass::NotFound), "violation"),
        // another status: no bucket
        (dv_line4(&s("A"), &s("B"), "blocked", &DV_SALL), Some(MissClass::NoBucket), "violation"),
    ];
    let mut imp: Vec<&(String, Option<MissClass>, &str)> = cases.iter().collect();
    imp.sort_unstable_by(|x, y| x.0.cmp(&y.0));
    let want: Vec<(MissClass, String, &str)> = imp
        .iter()
        .filter_map(|(l, c, d)| c.map(|c| (c, l.clone(), *d)))
        .collect();
    assert_eq!(want.len(), 6);
    let imp_lines: Vec<&str> = imp.iter().map(|c| c.0.as_str()).collect();
    let sp = file(&dir, "spec.jsonl", DV_HEAD4, &spec);
    let ip = file(&dir, "impl.jsonl", DV_HEAD4, &imp_lines);
    type Answer = (Verdict, Vec<(MissClass, String)>, Vec<(String, usize, usize)>, (usize, usize, usize));
    let answer = |r: &JoinReport| -> Answer {
        let d = r.decide.as_ref().expect("conformance: dechash: decide ran");
        (
            r.verdict,
            r.uncovered.clone(),
            d.entries
                .iter()
                .map(|e| (e.decision.outcome.word().to_owned(), e.decision.group, e.decision.effective))
                .collect(),
            (d.violations, d.false_alarms, d.unresolved),
        )
    };
    let fresh = answer(&conf_join_decide(&sp, &ip, 1000).unwrap());
    // by hand
    assert_eq!(fresh.0, Verdict::Violation);
    assert_eq!(
        fresh.1,
        want.iter().map(|(c, l, _)| (*c, l.clone())).collect::<Vec<_>>(),
        "conformance: dechash: the uncovered lines"
    );
    assert_eq!(
        fresh.2.iter().map(|(w, _, _)| w.as_str()).collect::<Vec<_>>(),
        want.iter().map(|(_, _, d)| *d).collect::<Vec<_>>(),
        "conformance: dechash: the decide outcomes"
    );
    assert_eq!(fresh.3, (5, 1, 0));
    for ((w, k, _), (c, l, _)) in fresh.2.iter().zip(&want) {
        let k_want = match (c, l.contains(r#""A"}],"b":[{"s":"B""#)) {
            (MissClass::NotFound, true) => 2,
            (MissClass::NotFound, false) => 1,
            _ => 0,
        };
        assert_eq!(*k, k_want, "conformance: dechash: k of {l} ({w})");
    }
    // the old behaviour (a constant key: one chain per shape) and the merge
    let mut old = None;
    crate::conformance::sig::with_test_key(
        |_| 0,
        || old = Some(answer(&conf_join_decide(&sp, &ip, 1000).unwrap())),
    );
    assert_eq!(old.unwrap(), fresh, "conformance: dechash: constant key");
    let merged = answer(&conf_join_merge_decide(&sp, &ip, 1000).unwrap());
    assert_eq!(merged, fresh, "conformance: dechash: merge join");
    // Without --decide: the same verdict and lines.
    let plain = join_ok(&sp, &ip);
    assert_eq!((plain.verdict, plain.uncovered.clone()), (fresh.0, fresh.1.clone()));
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Added by the tester (feat/cj-mem, `CJ-MEM` (a)–(e)).
// ---------------------------------------------------------------------------

/// The reader before `CJ-MEM` (the base snapshot's `read_file`, copied): the
/// file read whole by `read_to_string`, split by `str::lines`, one `HashMap`
/// of every key. The oracle of the line reader's equivalence.
fn cjm_old_read_file(
    path: &Path,
) -> Result<crate::conformance::interchange::ReadFile, crate::conformance::interchange::JoinError> {
    use crate::conformance::interchange::{header_of, parse_line_n, sorted_names, JoinError, ReadFile};
    let at = |line: Option<usize>, what: String| {
        JoinError(match line {
            Some(n) => format!("{}: line {n}: {what}", path.display()),
            None => format!("{}: {what}", path.display()),
        })
    };
    let text = std::fs::read_to_string(path).map_err(|e| at(None, e.to_string()))?;
    let mut raw = text.lines();
    let first = raw
        .next()
        .ok_or_else(|| at(None, "the file is empty".to_string()))?;
    let head = header_of(first).map_err(|e| at(Some(1), e))?;
    let names = sorted_names(&head.visible);
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut lines = Vec::new();
    let mut ns = Vec::new();
    for (i, l) in raw.enumerate() {
        let number = i + 2;
        let (key, summary, n) = parse_line_n(l, &names).map_err(|e| at(Some(number), e))?;
        if let Some(earlier) = seen.insert(key.clone(), number) {
            return Err(JoinError(format!(
                "{}: line {number} repeats line {earlier}",
                path.display()
            )));
        }
        lines.push((number, key, summary));
        ns.push(n);
    }
    Ok(ReadFile { head, lines, ns })
}

/// A read file as text: the header, every line's number, normal form and
/// summary (`Debug`: hash, signature, estimate, order), the `n`s; or the
/// refusal's text.
fn cjm_render(
    r: &Result<crate::conformance::interchange::ReadFile, crate::conformance::interchange::JoinError>,
) -> String {
    match r {
        Err(e) => format!("ERR {}", e.0),
        Ok(f) => {
            let mut out = format!("{:?}\n", f.head);
            for (number, key, summary) in &f.lines {
                out.push_str(&format!("{number} {key} {summary:?}\n"));
            }
            out.push_str(&format!("{:?}\n", f.ns));
            out
        }
    }
}

fn cjm_write(dir: &Path, name: &str, bytes: &[u8]) -> PathBuf {
    let p = dir.join(name);
    std::fs::write(&p, bytes).unwrap();
    p
}

/// `ab_line` with an `n` (outside the normal form) and a value `k`.
fn cjm_line(k: usize, ab: u32, n: Option<u64>) -> String {
    let base = dv_line(&dv_acq(k), &dv_acq(k), ab);
    match n {
        None => base,
        Some(n) => format!("{},\"n\":{n}}}", &base[..base.len() - 1]),
    }
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (b), (c), (e)). The line
/// reader against the old whole-file reader on crafted files: line ends
/// (LF, CRLF, a lone `\r` at the end, `\r\r\n`, no final newline), the empty
/// file, header-only files, refused lines, invalid UTF-8 before / in / after a
/// refused header, a refused line or a duplicate, duplicates (by text and by
/// normal form, a third occurrence), a missing file, a directory, and a long
/// file with an invalid byte at its end after a refusal at line 2. Each case's
/// outcome is also derived by hand (`want`: the refusal's text, or the line
/// count), so that the oracle is not the only judge. Failing direction: a line
/// split unlike `str::lines`, a line refusal or duplicate reported before an
/// invalid byte later in the file, a duplicate naming the wrong earlier line.
#[test]
fn cjm_line_reader_equals_the_old_reader() {
    use crate::conformance::interchange::read_file;
    let dir = scratch("cjm-reader");
    let l1 = cjm_line(1, 1, Some(3));
    let l2 = cjm_line(2, 0, None);
    let l3 = cjm_line(3, 1, Some(1));
    // l1 with blanks after every colon: the same normal form, another text.
    let l1_spaced = l1.replace(':', ": ");
    assert_ne!(l1_spaced, l1);
    let bad = r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[],"b":[]},"counts":[],"x":1}"#;
    let h = AB;
    let cat = |parts: &[&[u8]]| -> Vec<u8> { parts.concat() };
    let utf8 = "stream did not contain valid UTF-8";
    // (name, bytes, want): want = Ok(number of lines) or Err(text after "<path>: ").
    let mut cases: Vec<(&str, Vec<u8>, Result<usize, String>)> = vec![
        ("empty", vec![], Err("the file is empty".into())),
        ("head-only-lf", cat(&[h.as_bytes(), b"\n"]), Ok(0)),
        ("head-only-nolf", h.as_bytes().to_vec(), Ok(0)),
        ("head-only-crlf", cat(&[h.as_bytes(), b"\r\n"]), Ok(0)),
        ("lf-only", b"\n".to_vec(), Err("line 1: the header is not JSON: EOF while parsing a value at line 1 column 0".into())),
        ("crlf-only", b"\r\n".to_vec(), Err("line 1: the header is not JSON: EOF while parsing a value at line 1 column 0".into())),
        (
            "crlf",
            cat(&[h.as_bytes(), b"\r\n", l1.as_bytes(), b"\r\n", l2.as_bytes(), b"\r\n"]),
            Ok(2),
        ),
        (
            "mixed-nolf",
            cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\r\n", l2.as_bytes(), b"\n", l3.as_bytes()]),
            Ok(3),
        ),
        // A lone `\r` at the end stays in the last line, which is then not
        // in the writers' form.
        ("trailing-cr-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\r"]),
            Err("line 3: the line is not in the form the writers emit".into())),
        // `\r\r\n`: one `\r` stays.
        ("cr-cr-lf", cat(&[h.as_bytes(), b"\r\r\n", l1.as_bytes(), b"\r\r\n"]), Err("line 1: the header is not in the form".into())),
        ("cr-cr-lf-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\r\r\n"]),
            Err("line 2: the line is not in the form the writers emit".into())),
        ("blank-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\n", l2.as_bytes(), b"\n"]),
            Err("line 3: not JSON: EOF while parsing a value at line 1 column 0".into())),
        ("bad-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", bad.as_bytes(), b"\n", l2.as_bytes(), b"\n"]),
            Err("line 3: unknown key `x`".into())),
        ("bad-line-then-utf8", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", bad.as_bytes(), b"\n", l2.as_bytes(), b"\n\xff\n"]),
            Err(utf8.into())),
        ("bad-line-then-utf8-nolf", cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n", l2.as_bytes(), b"\n\xe2\x82"]),
            Err(utf8.into())),
        ("utf8-in-bad-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n{\"x\":\"\xff\"}\n", l2.as_bytes(), b"\n"]),
            Err(utf8.into())),
        ("utf8-in-good-line-pos", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\xc3\n"]),
            Err(utf8.into())),
        ("dup", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n", l1.as_bytes(), b"\n"]),
            Err("line 4 repeats line 2".into())),
        // Not the writers' form: refused, not a duplicate.
        ("spaced", cat(&[h.as_bytes(), b"\n", l2.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1_spaced.as_bytes(), b"\n"]),
            Err("line 4: the line is not in the form the writers emit".into())),
        ("spaced-then-utf8", cat(&[h.as_bytes(), b"\n", l1_spaced.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff"]),
            Err(utf8.into())),
        ("dup-crlf", cat(&[h.as_bytes(), b"\r\n", l1.as_bytes(), b"\r\n", l1.as_bytes(), b"\n"]),
            Err("line 3 repeats line 2".into())),
        ("dup-third", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n", l3.as_bytes(), b"\n", l2.as_bytes(), b"\n", l2.as_bytes(), b"\n"]),
            Err("line 5 repeats line 3".into())),
        ("dup-then-utf8", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n\xfe"]),
            Err(utf8.into())),
        ("utf8-then-dup", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\xc3\n", l1.as_bytes(), b"\n"]),
            Err(utf8.into())),
        ("dup-then-bad", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n", bad.as_bytes(), b"\n"]),
            Err("line 3 repeats line 2".into())),
        ("bad-then-dup", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", bad.as_bytes(), b"\n", l1.as_bytes(), b"\n"]),
            Err("line 3: unknown key `x`".into())),
        ("bad-head", cat(&[b"{}\n", l1.as_bytes(), b"\n"]), Err("line 1: the header's `format` is not 1".into())),
        ("bad-head-then-utf8", cat(&[b"{}\n", l1.as_bytes(), b"\n\x80\n"]), Err(utf8.into())),
        ("utf8-in-head", cat(&[b"{\"\xff\"}\n", l1.as_bytes(), b"\n"]), Err(utf8.into())),
        ("bom-head", cat(&[b"\xef\xbb\xbf", h.as_bytes(), b"\n"]), Err("line 1: the header is not JSON".into())),
    ];
    // A long file: 3000 lines with `n`s, one 20 KiB line (a string value
    // across the reader's buffer), then the same with a refusal at line 2
    // and an invalid byte at the very end.
    let mut long: Vec<u8> = format!("{h}\n").into_bytes();
    let wide = format!(
        r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{{"s":"{}"}}],"b":[{{"r":"{}"}}]}},"counts":[0,1]}}"#,
        "é".repeat(10_000),
        "é".repeat(10_000)
    );
    long.extend_from_slice(wide.as_bytes());
    long.push(b'\n');
    for k in 0..3000 {
        long.extend_from_slice(cjm_line(k + 10, (k % 2) as u32, (k % 2 == 0).then_some(k as u64 + 1)).as_bytes());
        long.extend_from_slice(if k % 5 == 0 { b"\r\n" } else { b"\n" });
    }
    cases.push(("long", long.clone(), Ok(3001)));
    let mut long_bad: Vec<u8> = format!("{h}\n{bad}\n").into_bytes();
    long_bad.extend_from_slice(&long[h.len() + 1..]);
    cases.push(("long-bad", long_bad.clone(), Err("line 2: unknown key `x`".into())));
    long_bad.push(0xff);
    cases.push(("long-bad-utf8", long_bad, Err(utf8.into())));
    let mut long_dup = long.clone();
    long_dup.extend_from_slice(wide.as_bytes());
    cases.push(("long-dup", long_dup.clone(), Err("line 3003 repeats line 2".into())));
    long_dup.extend_from_slice(b"\n\xc0");
    cases.push(("long-dup-utf8", long_dup, Err(utf8.into())));

    let mut paths: Vec<(String, PathBuf, Result<usize, String>)> = cases
        .into_iter()
        .map(|(name, bytes, want)| (name.to_owned(), cjm_write(&dir, &format!("{name}.jsonl"), &bytes), want))
        .collect();
    paths.push(("missing".into(), dir.join("missing.jsonl"), Err("No such file or directory (os error 2)".into())));
    let sub = dir.join("a-directory");
    std::fs::create_dir_all(&sub).unwrap();
    paths.push(("directory".into(), sub, Err("Is a directory (os error 21)".into())));
    for (name, p, want) in &paths {
        let old = cjm_old_read_file(p);
        let new = read_file(p);
        assert_eq!(cjm_render(&new), cjm_render(&old), "conformance: CJ-MEM: {name}: new and old reader");
        match (want, &new) {
            (Ok(n), Ok(f)) => {
                assert_eq!(f.lines.len(), *n, "conformance: CJ-MEM: {name}: lines");
                assert_eq!(f.ns.len(), *n, "conformance: CJ-MEM: {name}: ns");
                // Numbers 2, 3, … in order; every key at its length.
                for (i, (number, key, _)) in f.lines.iter().enumerate() {
                    assert_eq!(*number, i + 2, "conformance: CJ-MEM: {name}: line number");
                    assert_eq!(key.capacity(), key.len(), "conformance: CJ-MEM (e): {name}: key capacity");
                }
            }
            (Err(w), Err(e)) => {
                let prefix = format!("{}: {w}", p.display());
                assert!(e.0.starts_with(&prefix), "conformance: CJ-MEM: {name}: got {:?}, want prefix {prefix:?}", e.0);
            }
            _ => panic!("conformance: CJ-MEM: {name}: got {}, want {want:?}", cjm_render(&new)),
        }
    }
    // The `n`s of the long file, by hand: k even → k + 1.
    let f = read_file(&paths.iter().find(|x| x.0 == "long").unwrap().1).unwrap();
    assert_eq!(f.ns[0], None);
    for k in 0..3000usize {
        assert_eq!(f.ns[k + 1], (k % 2 == 0).then_some(k as u64 + 1));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (c)). `SeenKeys` directly: a
/// kept key found by its hash and compared in full; an owned key; and, since
/// no seam forces two keys onto one 64-bit hash, a collision simulated by the
/// caller's `kept` view — the key registered at index 0 is `K`, but index 0
/// holds the different key `OTHER` (as if `OTHER` had taken `K`'s hash
/// first): `K` must not be reported, `add_indexed` must refuse the occupied
/// hash, and `K` stored owned must then be found with its own line.
#[test]
fn cjm_seen_keys() {
    use crate::conformance::interchange::SeenKeys;
    // Kept keys of the caller: (line number, key).
    let kept: Vec<(usize, String)> = vec![(2, "A".into()), (3, "B".into())];
    let view = |i: usize| (kept[i].0, kept[i].1.as_str());
    let mut s = SeenKeys::default();
    assert_eq!(s.check("A", view), None);
    assert!(s.add_indexed("A", 0));
    assert_eq!(s.check("A", view), Some(2));
    assert_eq!(s.check("B", view), None);
    assert!(s.add_indexed("B", 1));
    assert_eq!(s.check("B", view), Some(3));
    assert_eq!(s.check("C", view), None);
    // A prefix / extension of a kept key is another key.
    assert_eq!(s.check("AB", view), None);
    assert_eq!(s.check("", view), None);
    // An owned key (a line the caller does not keep).
    s.add_owned("T".into(), 7);
    assert_eq!(s.check("T", view), Some(7));
    assert_eq!(s.check("A", view), Some(2));
    // The simulated collision.
    let held: Vec<(usize, String)> = vec![(2, "OTHER".into())];
    let hview = |i: usize| (held[i].0, held[i].1.as_str());
    let mut c = SeenKeys::default();
    assert!(c.add_indexed("K", 0));
    assert_eq!(c.check("K", hview), None, "conformance: CJ-MEM: a held hash of another key is no duplicate");
    assert!(!c.add_indexed("K", 1), "conformance: CJ-MEM: the occupied hash is refused");
    c.add_owned("K".into(), 5);
    assert_eq!(c.check("K", hview), Some(5));
    // The hash slot still answers for the key that holds it.
    let real: Vec<(usize, String)> = vec![(2, "K".into())];
    assert_eq!(c.check("K", |i| (real[i].0, real[i].1.as_str())), Some(2));
}

/// Summaries over `a`, `b`, `ra`, `rb` (the `DV_HEAD4` header), parsed as the
/// join parses them.
fn cjm_summaries(lines: &[String]) -> Vec<crate::conformance::compact::CompactSummary> {
    use crate::conformance::interchange::{parse_line_n, sorted_names};
    let names = sorted_names(&["a", "b", "ra", "rb"].map(String::from));
    lines.iter().map(|l| parse_line_n(l, &names).unwrap().1).collect()
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (d)). `insert_sig_owned`
/// against `insert` on one sequence of summaries — new signatures, other
/// orders of a held signature, exact duplicates, a repeated block — on a set
/// and on a counting set, with real hashes and with every hash forced to one
/// value (one bucket: slots told apart by `Sig ==`): every step's (id,
/// outcome), the counters, the entries (with counts) and every query's answer
/// must be equal; the stored count is derived by hand (40 signatures × 3
/// distinct orders = 120 stored, 40 × 2 + 40 × 4 duplicates).
#[test]
fn cjm_insert_sig_owned_equals_insert() {
    use crate::conformance::compact::{CompactSummary, Inserted, SetIndex};
    let v = |k: usize| format!(r#"{{"t":"V","f":[{k}]}}"#);
    let line = |k: usize, o: &[u16; 12]| dv_line4(&v(k), &v(k + 1000), "done", o);
    let mut lines = Vec::new();
    for k in 0..40 {
        for o in [&DV_S1, &DV_S0, &DV_S1, &DV_S2, &DV_S0] {
            lines.push(line(k, o));
        }
    }
    for k in 0..40 {
        for o in [&DV_S2, &DV_S1, &DV_S0, &DV_S2] {
            lines.push(line(k, o));
        }
    }
    let real = cjm_summaries(&lines);
    let mut forced = real.clone();
    for s in &mut forced {
        s.hash = 0;
    }
    let mut queries: Vec<String> = Vec::new();
    for k in 0..45 {
        for o in [&DV_S0, &DV_S1, &DV_S2, &DV_SALL] {
            queries.push(line(k, o));
        }
    }
    queries.push(dv_line4(&v(1), &v(1002), "done", &DV_SALL));
    queries.push(dv_line4(&v(1), &v(1001), "blocked", &DV_SALL));
    let qreal = cjm_summaries(&queries);
    let mut qforced = qreal.clone();
    for s in &mut qforced {
        s.hash = 0;
    }
    for (what, seq, qs) in [("real", &real, &qreal), ("forced", &forced, &qforced)] {
        for counting in [false, true] {
            let mk = || if counting { SetIndex::with_multiplicities() } else { SetIndex::new() };
            let (mut a, mut b) = (mk(), mk());
            let mut stored = 0;
            for (i, s) in seq.iter().enumerate() {
                let x = a.insert(s);
                let CompactSummary { hash, sig, sig_est, ord } = s.clone();
                let y = b.insert_sig_owned(hash, sig, sig_est, &ord);
                assert_eq!(x, y, "conformance: CJ-MEM (d): {what} counting={counting}: step {i}");
                if matches!(x.1, Inserted::Stored(_)) {
                    stored += 1;
                }
            }
            assert_eq!(stored, 120, "conformance: CJ-MEM (d): {what}: stored");
            assert_eq!(a.stats(), b.stats(), "conformance: CJ-MEM (d): {what} counting={counting}: stats");
            assert_eq!(a.stats().duplicates, 40 * 2 + 40 * 4);
            assert_eq!(a.len(), b.len());
            let ea: Vec<String> = a.entries_counted().map(|e| format!("{e:?}")).collect();
            let eb: Vec<String> = b.entries_counted().map(|e| format!("{e:?}")).collect();
            assert_eq!(ea, eb, "conformance: CJ-MEM (d): {what} counting={counting}: entries");
            assert_eq!(ea.len(), 120);
            for (j, q) in qs.iter().enumerate() {
                assert_eq!(a.covers(q), b.covers(q), "conformance: CJ-MEM (d): {what}: query {j}");
            }
            assert_eq!(a.stats(), b.stats(), "conformance: CJ-MEM (d): {what} counting={counting}: stats after queries");
        }
    }
}

/// `PreRead`'s file against `read_file`'s, field by field.
fn cjm_same_file(
    what: &str,
    pre: &crate::conformance::interchange::ReadFile,
    path: &Path,
) {
    use crate::conformance::interchange::read_file;
    let rf = read_file(path).unwrap_or_else(|e| panic!("conformance: CJ-MEM: {what}: {e:?}"));
    assert_eq!(pre.head, rf.head, "conformance: CJ-MEM (a): {what}: head");
    assert_eq!(pre.ns, rf.ns, "conformance: CJ-MEM (a): {what}: ns");
    assert_eq!(pre.lines.len(), rf.lines.len(), "conformance: CJ-MEM (a): {what}: lines");
    for (x, y) in pre.lines.iter().zip(&rf.lines) {
        assert_eq!((x.0, &x.1), (y.0, &y.1), "conformance: CJ-MEM (a): {what}: number, key");
        assert_eq!(format!("{:?}", x.2), format!("{:?}", y.2), "conformance: CJ-MEM (a): {what}: summary");
    }
    assert_eq!(cjm_render(&Ok(rf)), cjm_render(&cjm_old_read_file(path)));
}

/// A join report as `conf-join` prints it, the timings masked (the three
/// join timings, decide's, the RSS).
fn cjm_join_text(r: &mut JoinReport) -> String {
    r.index_ms = 0;
    r.lookup_ms = 0;
    r.join_ms = 0;
    if let Some(d) = r.decide.as_mut() {
        d.ms = 0;
    }
    let m: String = r
        .measurements(0)
        .lines()
        .filter(|l| !l.starts_with("peak_rss_kb"))
        .map(|l| format!("{l}\n"))
        .collect();
    format!("{}{m}", r.render())
}

/// `dv_line4` with an `n`.
fn cjm_line4(x: &str, y: &str, rb: &str, counts: &[u16], n: u64) -> String {
    let l = dv_line4(x, y, rb, counts);
    format!("{},\"n\":{n}}}", &l[..l.len() - 1])
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (a)). `check_pairing_keep` on
/// two valid files with `n` fields (one spec line without) and CRLF line ends: the report equals `check_pairing`'s, the `PreRead` equals
/// `read_file` (and the old reader) for each file, and the join given it
/// prints what the join that reads the files prints, without and with
/// `decide` (violations, a false alarm, no-slot and no-bucket lines; the
/// uncovered `n` total). `keep` false and `--merge` give no `PreRead`.
#[test]
fn cjm_pre_read_equals_read_file_and_join() {
    use crate::conformance::interchange::{conf_join_decide, conf_join_pre};
    use crate::conformance::pairing::{check_pairing, check_pairing_keep, PairingOpts};
    let dir = scratch("cjm-pre");
    let s = |t: &str| format!("\"{t}\"");
    let v = |k: usize| format!(r#"{{"t":"V","f":[{k}]}}"#);
    let mut spec = vec![
        cjm_line4(&s("A"), &s("B"), "done", &DV_S1, 2),
        cjm_line4(&s("A"), &s("B"), "done", &DV_S2, 9),
        dv_line4(&s("A"), &s("C"), "done", &DV_SALL),
    ];
    for k in 0..200 {
        spec.push(cjm_line4(&v(k), &v(k + 1000), "done", &DV_SALL, k as u64 + 1));
    }
    let imp = vec![
        cjm_line4(&s("A"), &s("B"), "done", &DV_S0, 4),
        cjm_line4(&s("A"), &s("B"), "done", &DV_SALL, 1),
        cjm_line4(&s("A"), &s("C"), "done", &DV_S1, 6),
        cjm_line4(&s("A"), &s("D"), "done", &DV_SALL, 3),
        cjm_line4(&v(5), &v(1006), "done", &DV_SALL, 5),
        cjm_line4(&v(5), &v(1005), "done", &DV_SALL, 8),
        cjm_line4(&v(5), &v(1005), "done", &DV_S0, 7),
        cjm_line4(&s("A"), &s("B"), "blocked", &DV_SALL, 10),
    ];
    let crlf = |head: &str, ls: &[String]| -> Vec<u8> {
        let mut t = format!("{head}\r\n");
        for (i, l) in ls.iter().enumerate() {
            t.push_str(l);
            t.push_str(if i % 2 == 0 { "\r\n" } else { "\n" });
        }
        t.into_bytes()
    };
    let sp = cjm_write(&dir, "spec.jsonl", &crlf(DV_HEAD4, &spec));
    let ip = cjm_write(&dir, "impl.jsonl", &crlf(DV_HEAD4, &imp));
    let opts = PairingOpts { merge: false, decide: false };
    let plain = check_pairing(&sp, &ip, opts).unwrap();
    assert!(plain.passed(), "conformance: CJ-MEM: {}", plain.render());
    let keep = || {
        let (r, pre) = check_pairing_keep(&sp, &ip, opts, true).unwrap();
        assert_eq!(r.render(), plain.render(), "conformance: CJ-MEM (a): the report");
        pre.expect("conformance: CJ-MEM (a): a PreRead")
    };
    let pre = keep();
    assert_eq!(pre.spec.lines.len(), spec.len());
    assert_eq!(pre.imp.lines.len(), imp.len());
    assert_eq!(pre.spec.ns[2], None);
    assert_eq!(pre.imp.ns[0], Some(4));
    cjm_same_file("spec", &pre.spec, &sp);
    cjm_same_file("impl", &pre.imp, &ip);
    // keep false, --merge: no PreRead; the reports as check_pairing's.
    let (r, none) = check_pairing_keep(&sp, &ip, opts, false).unwrap();
    assert!(none.is_none());
    assert_eq!(r.render(), plain.render());
    let mopts = PairingOpts { merge: true, decide: false };
    let (r, none) = check_pairing_keep(&sp, &ip, mopts, true).unwrap();
    assert!(none.is_none(), "conformance: CJ-MEM (a): no PreRead under --merge");
    assert_eq!(r.render(), check_pairing(&sp, &ip, mopts).unwrap().render());
    // The joins.
    let mut a = conf_join_pre(&sp, &ip, None, Some(pre)).unwrap();
    let mut b = join_ok(&sp, &ip);
    let mut c = conf_join_pre(&sp, &ip, None, None).unwrap();
    assert_eq!(b.verdict, Verdict::Violation);
    // Uncovered by hand: S0 of A/B, A/C S1, A/D, V5/V1006, V5/V1005 S0, blocked.
    assert_eq!(b.uncovered.len(), 6);
    assert_eq!(b.uncovered_total, Some(4 + 6 + 3 + 5 + 7 + 10));
    let tb = cjm_join_text(&mut b);
    assert_eq!(cjm_join_text(&mut a), tb, "conformance: CJ-MEM (a): join with PreRead");
    assert_eq!(cjm_join_text(&mut c), tb, "conformance: CJ-MEM (a): join_pre without PreRead");
    let mut a = conf_join_pre(&sp, &ip, Some(1000), Some(keep())).unwrap();
    let mut b = conf_join_decide(&sp, &ip, 1000).unwrap();
    let mut c = conf_join_pre(&sp, &ip, Some(1000), None).unwrap();
    {
        let d = b.decide.as_ref().unwrap();
        assert_eq!((d.violations, d.false_alarms, d.unresolved), (5, 1, 0));
    }
    let tb = cjm_join_text(&mut b);
    assert!(tb.contains("decide_violations: 5\n"), "conformance: CJ-MEM: {tb}");
    assert_eq!(cjm_join_text(&mut a), tb, "conformance: CJ-MEM (a): decide with PreRead");
    assert_eq!(cjm_join_text(&mut c), tb, "conformance: CJ-MEM (a): decide join_pre without PreRead");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (a)). A line that does not
/// parse (an unknown key) in one file: the pairing check passes (the line
/// counts for C6 by its text only), gives no `PreRead`, and the join then
/// refuses with `read_file`'s text — the old reader's — naming the line.
#[test]
fn cjm_no_pre_read_when_a_line_does_not_parse() {
    use crate::conformance::interchange::{conf_join_pre, read_file};
    use crate::conformance::pairing::{check_pairing, check_pairing_keep, PairingOpts};
    let dir = scratch("cjm-nopre");
    let good: Vec<String> = (0..20).map(|k| cjm_line(k, 1, Some(2))).collect();
    let mut bad = good.clone();
    bad.insert(7, format!("{},\"x\":1}}", &good[3][..good[3].len() - 1]));
    let gp = file(&dir, "good.jsonl", AB, &good);
    let bp = file(&dir, "bad.jsonl", AB, &bad);
    let opts = PairingOpts::default();
    for (what, sp, ip, at) in [("spec", &bp, &gp, &bp), ("impl", &gp, &bp, &bp)] {
        let (r, pre) = check_pairing_keep(sp, ip, opts, true).unwrap();
        assert!(r.passed(), "conformance: CJ-MEM: {what}: {}", r.render());
        assert_eq!(r.render(), check_pairing(sp, ip, opts).unwrap().render());
        assert!(pre.is_none(), "conformance: CJ-MEM (a): {what}: no PreRead");
        for decide in [None, Some(1000)] {
            let e = conf_join_pre(sp, ip, decide, None).unwrap_err();
            let want = format!("{}: line 9: unknown key `x`", at.display());
            assert_eq!(e.0, want, "conformance: CJ-MEM: {what}: the join's refusal");
            assert_eq!(read_file(at).err().unwrap().0, want);
            assert_eq!(cjm_old_read_file(at).err().unwrap().0, want);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Added by the tester (feat/cj-mem, `CJ-MEM` (c) in the pairing check). C6
/// over kept lines, a line that does not parse (by text), and lines after it
/// (kept no more: owned), a line not in the writers' form (by text), and a
/// third occurrence: the failures derived by hand, the same with and without
/// `keep`; under `--merge` the order checks by hand.
#[test]
fn cjm_pairing_c6_unchanged() {
    use crate::conformance::pairing::{check_pairing, check_pairing_keep, PairingOpts};
    let dir = scratch("cjm-c6");
    let la = cjm_line(1, 1, None);
    let lb = cjm_line(2, 1, Some(5));
    let lc = cjm_line(3, 0, None);
    let junk = r#"{"x":1}"#.to_string();
    let lines = vec![
        la.clone(),                 // 2
        la.replace(':', ": "),      // 3: not parsed (not the writers' form): by text
        junk.clone(),               // 4: not parsed
        junk.clone(),               // 5: repeats 4 (text)
        la.clone(),                 // 6: repeats 2 (kept, after the refusal)
        lb.clone(),                 // 7: owned
        lb.clone(),                 // 8: repeats 7
        la.clone(),                 // 9: repeats 2
        lc.clone(),                 // 10
    ];
    let sp = file(&dir, "spec.jsonl", AB, &lines);
    let ip = file(&dir, "impl.jsonl", AB, &[la.clone(), lb.clone(), lc.clone()]);
    let want: Vec<String> = [(5, 4), (6, 2), (8, 7), (9, 2)]
        .iter()
        .map(|(n, m)| format!("C6 {}: line {n} repeats line {m}", sp.display()))
        .collect();
    let opts = PairingOpts::default();
    let plain = check_pairing(&sp, &ip, opts).unwrap();
    let got: Vec<String> = plain.failures.iter().map(|f| format!("{} {}", f.row, f.what)).collect();
    assert_eq!(got, want, "conformance: CJ-MEM (c): C6");
    let (r, pre) = check_pairing_keep(&sp, &ip, opts, true).unwrap();
    assert_eq!(r.render(), plain.render());
    assert!(pre.is_none());
    // The same lines with the refusal last: kept up to it.
    let lines2 = vec![la.clone(), lb.clone(), la.clone(), lc.clone(), lb.clone(), junk.clone()];
    let sp2 = file(&dir, "spec2.jsonl", AB, &lines2);
    let (r, pre) = check_pairing_keep(&sp2, &ip, opts, true).unwrap();
    let got: Vec<String> = r.failures.iter().map(|f| format!("{} {}", f.row, f.what)).collect();
    let d = sp2.display();
    assert_eq!(got, vec![format!("C6 {d}: line 4 repeats line 2"), format!("C6 {d}: line 6 repeats line 3")]);
    assert_eq!(r.render(), check_pairing(&sp2, &ip, opts).unwrap().render());
    assert!(pre.is_none());
    // --merge: the order checks.
    let mut sorted = vec![la.clone(), lb.clone(), lc.clone()];
    sorted.sort();
    let merged = vec![sorted[0].clone(), sorted[2].clone(), sorted[1].clone(), sorted[1].clone()];
    let sp3 = file(&dir, "spec3.jsonl", AB, &merged);
    let mopts = PairingOpts { merge: true, decide: false };
    let (r, pre) = check_pairing_keep(&sp3, &ip, mopts, true).unwrap();
    let d = sp3.display();
    let got: Vec<String> = r.failures.iter().map(|f| format!("{} {}", f.row, f.what)).collect();
    assert_eq!(
        got,
        vec![
            format!("C6 {d}: line 4 precedes line 3 in byte order (--merge needs sorted files)"),
            format!("C6 {d}: line 5 repeats line 4"),
        ]
    );
    assert_eq!(r.render(), check_pairing(&sp3, &ip, mopts).unwrap().render());
    assert!(pre.is_none());
    let _ = std::fs::remove_dir_all(&dir);
}

/// A reader that serves `data` in pieces of at most `chunk` bytes and fails
/// with an `io::Error` (every call from then on) once `fail_at` bytes are
/// served; with `interrupt`, its first call is `Interrupted` (retried by both
/// readers).
struct CjmFailAfter {
    data: Vec<u8>,
    pos: usize,
    fail_at: Option<usize>,
    chunk: usize,
    interrupt: bool,
}

const CJM_READ_ERROR: &str = "injected read failure";

impl std::io::Read for CjmFailAfter {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        if self.interrupt {
            self.interrupt = false;
            return Err(std::io::Error::new(std::io::ErrorKind::Interrupted, "interrupted"));
        }
        let end = self.fail_at.unwrap_or(usize::MAX).min(self.data.len());
        if self.pos >= end {
            return match self.fail_at {
                Some(f) if self.pos >= f => Err(std::io::Error::other(CJM_READ_ERROR)),
                _ => Ok(0),
            };
        }
        let n = out.len().min(self.chunk).min(end - self.pos);
        out[..n].copy_from_slice(&self.data[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}

/// The old reader over any `Read`: `read_to_string` (the old precedence),
/// then the old line loop; `label` in place of the path.
fn cjm_old_over<R: std::io::Read>(
    label: &str,
    mut r: R,
) -> Result<crate::conformance::interchange::ReadFile, crate::conformance::interchange::JoinError> {
    use crate::conformance::interchange::{header_of, parse_line_n, sorted_names, JoinError, ReadFile};
    let at = |line: Option<usize>, what: String| {
        JoinError(match line {
            Some(n) => format!("{label}: line {n}: {what}"),
            None => format!("{label}: {what}"),
        })
    };
    let mut text = String::new();
    r.read_to_string(&mut text).map_err(|e| at(None, e.to_string()))?;
    let mut raw = text.lines();
    let first = raw.next().ok_or_else(|| at(None, "the file is empty".to_string()))?;
    let head = header_of(first).map_err(|e| at(Some(1), e))?;
    let names = sorted_names(&head.visible);
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut lines = Vec::new();
    let mut ns = Vec::new();
    for (i, l) in raw.enumerate() {
        let number = i + 2;
        let (key, summary, n) = parse_line_n(l, &names).map_err(|e| at(Some(number), e))?;
        if let Some(earlier) = seen.insert(key.clone(), number) {
            return Err(JoinError(format!("{label}: line {number} repeats line {earlier}")));
        }
        lines.push((number, key, summary));
        ns.push(n);
    }
    Ok(ReadFile { head, lines, ns })
}

/// Added by the tester (feat/cj-mem, gate cjmem-01). The precedence of
/// `read_to_string` — a read error anywhere, then invalid UTF-8 anywhere,
/// then the first line's own refusal or duplicate — through
/// `FileLines::from_reader` on a reader that fails after given bytes: (1)
/// `FileLines` called directly (`next_line`, `rest_error`) with the outcome
/// derived by hand; (2) `read_lines` (`read_file`'s body) over it against
/// `Read::read_to_string` on the same reader, for invalid UTF-8 then a read
/// error (also inside one line), a read error alone (at byte 0, in the
/// header, mid-line, at the end), and a header refusal, a line refusal or a
/// duplicate each followed by invalid UTF-8 and a read error, by invalid
/// UTF-8 alone and by a read error alone; every case under pieces of 1, 3
/// and 4096 bytes, buffer capacities 1, 2, 7 and 8192, with and without an
/// `Interrupted` first call. Failing direction: invalid UTF-8 or a line's
/// refusal reported where a later read error is the file's refusal.
#[test]
fn cjm_injected_read_errors_keep_read_to_string_precedence() {
    use crate::conformance::interchange::{read_lines, FileLines};
    use std::io::BufReader;
    let utf8 = "stream did not contain valid UTF-8".to_string();
    let rd = CJM_READ_ERROR.to_string();
    let fl = |data: &[u8], fail_at: Option<usize>| {
        FileLines::from_reader(BufReader::with_capacity(
            4,
            CjmFailAfter { data: data.to_vec(), pos: 0, fail_at, chunk: 3, interrupt: false },
        ))
    };
    let h = AB;
    let l1 = cjm_line(1, 1, Some(3));
    let l2 = cjm_line(2, 0, None);
    let bad = r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[],"b":[]},"counts":[],"x":1}"#;
    let cat = |parts: &[&[u8]]| -> Vec<u8> { parts.concat() };

    // (1) FileLines directly.
    let d = cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]);
    let mut f = fl(&d, Some(d.len()));
    assert_eq!(f.next_line().unwrap().as_deref(), Some(h));
    assert_eq!(f.next_line().unwrap(), Some(l1.clone()));
    assert_eq!(f.next_line(), Err(rd.clone()), "conformance: CJ-MEM: invalid UTF-8, then a read error");
    let mut f = fl(&d, None);
    f.next_line().unwrap();
    f.next_line().unwrap();
    assert_eq!(f.next_line(), Err(utf8.clone()), "conformance: CJ-MEM: invalid UTF-8 alone");
    let d2 = cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n"]);
    let mut f = fl(&d2, Some(h.len() + 1 + 10));
    assert_eq!(f.next_line().unwrap().as_deref(), Some(h));
    assert_eq!(f.next_line(), Err(rd.clone()), "conformance: CJ-MEM: a read error alone");
    let mut f = fl(&d2, Some(0));
    assert_eq!(f.next_line(), Err(rd.clone()), "conformance: CJ-MEM: a read error at byte 0");
    // rest_error after a refusal at line 2 (the caller's), the rest varied.
    for (rest, fail, want) in [
        (cat(&[b"\xff\n", l2.as_bytes(), b"\n"]), true, Some(rd.clone())),
        (cat(&[b"\xff\n", l2.as_bytes(), b"\n\xfe"]), true, Some(rd.clone())),
        (cat(&[b"\xff\n", l2.as_bytes(), b"\n"]), false, Some(utf8.clone())),
        (cat(&[l2.as_bytes(), b"\n"]), true, Some(rd.clone())),
        (cat(&[l2.as_bytes(), b"\n"]), false, None),
        (vec![], false, None),
        (vec![], true, Some(rd.clone())),
    ] {
        let d = cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n", &rest]);
        let mut f = fl(&d, fail.then_some(d.len()));
        f.next_line().unwrap();
        assert_eq!(f.next_line().unwrap().as_deref(), Some(bad));
        assert_eq!(f.rest_error(), want, "conformance: CJ-MEM: rest_error after {:?}", String::from_utf8_lossy(&rest));
    }

    // (2) read_file's body against read_to_string.
    let end = usize::MAX;
    // (name, data, fail_at (end = after the data), want: the text after "<label>: ")
    let cases: Vec<(&str, Vec<u8>, Option<usize>, String)> = vec![
        ("utf8-then-err", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("utf8-then-err-same-line", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff", l2.as_bytes(), b"\n"]), Some(usize::MAX - 5), rd.clone()),
        ("err-alone-end", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("err-alone-midline", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes(), b"\n"]), Some(usize::MAX - 10), rd.clone()),
        ("err-at-0", vec![], Some(0), rd.clone()),
        ("err-in-head", cat(&[h.as_bytes(), b"\n"]), Some(5), rd.clone()),
        ("head-refusal-utf8-err", cat(&[b"{}\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("head-refusal-utf8", cat(&[b"{}\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), None, utf8.clone()),
        ("head-refusal-err", cat(&[b"{}\n", l1.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("head-refusal", cat(&[b"{}\n", l1.as_bytes(), b"\n"]), None, "line 1: the header's `format` is not 1".into()),
        ("line-refusal-utf8-err", cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("line-refusal-utf8", cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), None, utf8.clone()),
        ("line-refusal-err", cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("line-refusal", cat(&[h.as_bytes(), b"\n", bad.as_bytes(), b"\n", l2.as_bytes(), b"\n"]), None, "line 2: unknown key `x`".into()),
        ("dup-utf8-err", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("dup-utf8", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n\xff\n", l2.as_bytes(), b"\n"]), None, utf8.clone()),
        ("dup-err", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes()]), Some(end), rd.clone()),
        ("dup", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n", l1.as_bytes(), b"\n", l2.as_bytes()]), None, "line 3 repeats line 2".into()),
        ("utf8-then-dup-err", cat(&[h.as_bytes(), b"\n", l1.as_bytes(), b"\n\xc3\n", l1.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("two-utf8-err", cat(&[h.as_bytes(), b"\n\xff\n\xfe\n", l1.as_bytes(), b"\n"]), Some(end), rd.clone()),
        ("clean", cat(&[h.as_bytes(), b"\r\n", l1.as_bytes(), b"\n", l2.as_bytes()]), None, String::new()),
    ];
    let mut runs = 0;
    for (name, data, fail_at, want) in &cases {
        // `usize::MAX - k`: k bytes before the end.
        let fail_at = fail_at.map(|f| if f > data.len() { data.len() - (usize::MAX - f) } else { f });
        for chunk in [1, 3, 4096] {
            for cap in [1, 2, 7, 8192] {
                for interrupt in [false, true] {
                    let mk = || CjmFailAfter { data: data.clone(), pos: 0, fail_at, chunk, interrupt };
                    let old = cjm_old_over("F", mk());
                    let new = read_lines(Path::new("F"), FileLines::from_reader(BufReader::with_capacity(cap, mk())));
                    let tag = format!("{name} chunk={chunk} cap={cap} interrupt={interrupt}");
                    assert_eq!(cjm_render(&new), cjm_render(&old), "conformance: CJ-MEM: {tag}: new and old");
                    if want.is_empty() {
                        assert_eq!(new.map(|f| f.lines.len()).ok(), Some(2), "conformance: CJ-MEM: {tag}");
                    } else {
                        assert_eq!(new.err().map(|e| e.0), Some(format!("F: {want}")), "conformance: CJ-MEM: {tag}");
                    }
                    runs += 1;
                }
            }
        }
    }
    assert_eq!(runs, cases.len() * 24);
}

/// Added by the tester (feat/cj-mem, gate cjmem-01, optional). `ord_u16`'s
/// refusal names the specification line through the `PreRead` path as
/// through the join's own reading: a signature with a word of 65536 events
/// (a 32-bit order) at lines 4 (`b` after 65535 of `a`'s events: fits) and
/// 6 (after 65536: refused), an implementation line of that signature that
/// no specification order covers; with `decide` both paths refuse with
/// "decide: <spec>: line 6: count 65536 exceeds 65535", without it both
/// joins print the same report.
#[test]
fn cjm_decide_ord_refusal_line_through_pre_read() {
    use crate::conformance::interchange::{conf_join_decide, conf_join_pre};
    use crate::conformance::pairing::{check_pairing_keep, PairingOpts};
    const N: usize = 65_536;
    let dir = scratch("cjm-ord");
    let big = |b_after: usize| -> String {
        let mut s = String::from(r#"{"statuses":{"a":"done","b":"done"},"words":{"a":["#);
        s.push_str(&vec![r#"{"s":"x"}"#; N].join(","));
        s.push_str(r#"],"b":[{"r":"x"}]},"counts":["#);
        s.push_str(&vec!["0"; N].join(","));
        s.push_str(&format!(",{b_after}]}}"));
        s
    };
    let spec = vec![cjm_line(1, 1, None), cjm_line(2, 1, None), big(N - 1), cjm_line(3, 0, None), big(N)];
    let imp = vec![cjm_line(1, 1, None), big(0)];
    let sp = file(&dir, "spec.jsonl", AB, &spec);
    let ip = file(&dir, "impl.jsonl", AB, &imp);
    let keep = || {
        let (r, pre) = check_pairing_keep(&sp, &ip, PairingOpts::default(), true).unwrap();
        assert!(r.passed(), "conformance: CJ-MEM: {}", r.render());
        pre.expect("conformance: CJ-MEM: a PreRead")
    };
    let want = format!("decide: {}: line 6: count 65536 exceeds 65535", sp.display());
    let old = conf_join_decide(&sp, &ip, 1000).err().map(|e| e.0);
    let new = conf_join_pre(&sp, &ip, Some(1000), Some(keep())).err().map(|e| e.0);
    assert_eq!(old.as_deref(), Some(want.as_str()), "conformance: CJ-MEM: the join's own reading");
    assert_eq!(new, old, "conformance: CJ-MEM: through PreRead");
    let mut a = conf_join_pre(&sp, &ip, None, Some(keep())).unwrap();
    let mut b = join_ok(&sp, &ip);
    assert_eq!(b.uncovered.len(), 1);
    assert_eq!(cjm_join_text(&mut a), cjm_join_text(&mut b));
    let _ = std::fs::remove_dir_all(&dir);
}

// =========================================================================
// Hiding (HIDING-DESIGN §5, JMC-REMAINING §12; the tester's): a receive that
// read ⊥ leaves the exported word, and the reader still accepts `{"r":null}`.
// =========================================================================

/// `b` polls once (⊥ or `a`'s 0); `a` sends 0 to `b`. Derived: two lines, the ⊥
/// one with `b`'s word empty and one count (`a`'s send sees none of `b`'s
/// events). Failing direction: `{"r":null}` in `b`'s word (the old form).
#[test]
fn hiding_a_bottom_receive_leaves_the_exported_word() {
    let dir = scratch("hiding-bottom");
    let path = dir.join("bottom.jsonl");
    let cc = small_cc(&["a", "b"], ConsType::FIFO);
    let p: Entry = Arc::new(|| {
        let b = named("b", || {
            let _: Option<usize> = crate::recv_msg();
        });
        let tb = b.thread().id();
        named("a", move || crate::send_msg(tb, 0usize));
    });
    let st = ex(&cc, &p, &header("hiding-bottom"), &path).unwrap();
    let (_, lines) = read_jsonl(&path);
    let got: BTreeSet<String> = lines.into_iter().collect();
    let want: BTreeSet<String> = [
        r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[{"s":0}],"b":[]},"counts":[0]}"#,
        r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[{"s":0}],"b":[{"r":0}]},"counts":[0,1]}"#,
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    assert_eq!(got, want, "conformance: hiding: ⊥ in the word");
    assert_eq!(st.lines, 2);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Older files: a line holding `{"r":null}` is still read (normal form
/// unchanged), and joins against itself.
#[test]
fn hiding_the_reader_still_accepts_r_null() {
    let old = r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[{"s":0}],"b":[{"r":null}]},"counts":[0,0]}"#;
    let names = ["a".to_owned(), "b".to_owned()];
    assert_eq!(normal_line(old, &names).unwrap(), old);
    let dir = scratch("hiding-rnull");
    let spec = file(&dir, "spec.jsonl", AB, &[old]);
    let imp = file(&dir, "impl.jsonl", AB, &[old]);
    let r = join_ok(&spec, &imp);
    assert!(r.uncovered.is_empty() && r.verdict == Verdict::Conforms, "conformance: {}", r.render());
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Added by the tester (feat/pairing-oneparse, `ONE-PARSE`).
// ---------------------------------------------------------------------------

/// The pairing check before `ONE-PARSE`: `pairing.rs` at e228278, copied
/// verbatim but for its module documentation (the oracle of the differential
/// tests below). Its `read_side` parses every line with `serde_json`, runs C10
/// on the raw `counts` and `words`, calls `parse_line_n`, and walks the tags
/// of an accepted line (C13, C13u, C18). One change: `walk` is `pub(super)`.
#[allow(dead_code)]
mod op_old {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::io::{BufRead, BufReader};
    use std::path::Path;

    use serde_json::Value;

    use crate::conformance::interchange::{parse_line_n, sorted_names, JoinError, PreRead, ReadFile, SeenKeys};

    /// The largest count either reader accepts (JMC reads counts as `int`).
    const COUNT_MAX: u64 = (1 << 31) - 1;
    /// The largest count `--decide` classifies.
    const DECIDE_COUNT_MAX: u64 = u16::MAX as u64;
    /// The longest word, in events, whose counts stay within [`COUNT_MAX`].
    const WORD_MAX: u64 = COUNT_MAX;

    /// How the files will be joined, which decides the C6 and C10 rules.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct PairingOpts {
        /// `--merge`: the lines must be in byte order.
        pub merge: bool,
        /// `--decide`: a count above 65535 is warned about.
        pub decide: bool,
    }

    /// One failed or warned row.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PairingItem {
        /// The contract row, `C2` … `C18` (`C13u` included).
        pub row: &'static str,
        pub what: String,
    }

    /// The check's result: the failures (the join must not run) and the warnings
    /// (it may).
    #[derive(Clone, Debug, Default)]
    pub struct PairingReport {
        pub failures: Vec<PairingItem>,
        pub warnings: Vec<PairingItem>,
    }

    impl PairingReport {
        pub fn passed(&self) -> bool {
            self.failures.is_empty()
        }

        /// One line per failure, then one per warning, then the outcome:
        /// `pairing: C<n>: …`, `pairing: warning: C<n>: …`, `pairing: ok` or
        /// `pairing: failed (<k> checks)`.
        pub fn render(&self) -> String {
            let mut out = String::new();
            for f in &self.failures {
                out.push_str(&format!("pairing: {}: {}\n", f.row, f.what));
            }
            for w in &self.warnings {
                out.push_str(&format!("pairing: warning: {}: {}\n", w.row, w.what));
            }
            if self.passed() {
                out.push_str("pairing: ok\n");
            } else {
                out.push_str(&format!("pairing: failed ({} checks)\n", self.failures.len()));
            }
            out
        }
    }

    /// What one file contributes to the check.
    struct Side {
        visible: Option<Vec<String>>,
        roles: Option<Vec<String>>,
        model: Option<String>,
        enumeration: Option<String>,
        /// Tag → the field arities it is used with.
        tags: BTreeMap<String, BTreeSet<usize>>,
        /// Whether `tags` is the side's: false for a program, whose tags are known
        /// only from the values it sends.
        tags_known: bool,
    }

    /// The program side of `online --spec`'s pairing check: what the run would
    /// write in its own header.
    #[derive(Clone, Debug)]
    pub struct ProgramSide {
        /// The visible role names, byte-sorted.
        pub visible: Vec<String>,
        /// The visible names and the payload's role names, byte-sorted.
        pub roles: Vec<String>,
        /// The run's model, `None` when it has no summary-format name (the run
        /// refuses that itself).
        pub model: Option<String>,
    }

    /// Verifies the pairing restrictions of `spec` and `imp` (see the module
    /// documentation). `Err` for a file that cannot be read, a header or line that
    /// is not a JSON object, or a header the reader refuses (with the reader's text).
    pub fn check_pairing(spec: &Path, imp: &Path, opts: PairingOpts) -> Result<PairingReport, JoinError> {
        check_pairing_keep(spec, imp, opts, false).map(|(r, _)| r)
    }

    /// `CJ-MEM` (a): [`check_pairing`], and with `keep` (outside `--merge`) the
    /// two files as the join's reader reads them, when every line of both parsed:
    /// the join then reads neither file again. `None` when a line did not parse
    /// (the join's reader refuses it with its own text) or `keep` is false. Only
    /// meaningful when the report passed: a failed check refuses the join.
    pub fn check_pairing_keep(
        spec: &Path,
        imp: &Path,
        opts: PairingOpts,
        keep: bool,
    ) -> Result<(PairingReport, Option<PreRead>), JoinError> {
        let keep = keep && !opts.merge;
        let mut report = PairingReport::default();
        let (s, sf) = read_side(spec, opts, &mut report, keep)?;
        let (i, imf) = read_side(imp, opts, &mut report, keep)?;
        unit_fields(&s, "specification", &mut report);
        unit_fields(&i, "implementation", &mut report);
        compare(&s, &i, true, &mut report);
        let pre = match (sf, imf) {
            (Some(spec), Some(imp)) => Some(PreRead { spec, imp }),
            _ => None,
        };
        Ok((report, pre))
    }

    /// The pairing check of `online --spec`: the specification file against the
    /// program that will run (see the module documentation). The rows are those of
    /// [`check_pairing`] with the program in the implementation's place, except
    /// two: C3 checks only that the models are equal, since the online check runs
    /// under every model it can name (`cd` included), not only a join's; and C13
    /// and C13u are not checked and give no warning, since a program's tags and arities are
    /// known only from the values it sends. `Err` as for [`check_pairing`].
    pub fn check_pairing_program(
        spec: &Path,
        program: &ProgramSide,
        opts: PairingOpts,
    ) -> Result<PairingReport, JoinError> {
        let mut report = PairingReport::default();
        let (s, _) = read_side(spec, opts, &mut report, false)?;
        let i = Side {
            visible: Some(program.visible.clone()),
            roles: Some(program.roles.clone()),
            model: program.model.clone(),
            enumeration: None,
            tags: BTreeMap::new(),
            tags_known: false,
        };
        compare(&s, &i, false, &mut report);
        Ok(report)
    }

    /// The rows that compare the two sides: C2's equality, C3, C4 and C13. `join`:
    /// the models must also be ones a join supports.
    fn compare(s: &Side, i: &Side, join: bool, report: &mut PairingReport) {
        let fail = |r: &mut PairingReport, row, what: String| r.failures.push(PairingItem { row, what });

        // C2: equal lists (each list's own order was checked while reading).
        if let (Some(a), Some(b)) = (&s.visible, &i.visible) {
            if a != b {
                fail(report, "C2", format!("the two `visible` lists differ: {a:?} and {b:?}"));
            }
        }
        if let (Some(a), Some(b)) = (&s.roles, &i.roles) {
            if a != b {
                fail(report, "C2", format!("the two `roles` lists differ: {a:?} and {b:?}"));
            }
        }
        // C3.
        match (&s.model, &i.model) {
            (Some(a), Some(b)) => {
                if a != b {
                    fail(report, "C3", format!("the two models differ: {a} and {b}"));
                }
                for (m, side) in [(a, "specification"), (b, "implementation")].into_iter().filter(|_| join) {
                    if m != "p2p" && m != "asyn" {
                        fail(
                            report,
                            "C3",
                            format!("the {side}'s model `{m}` is not supported for a join (p2p or asyn)"),
                        );
                    }
                }
            }
            // A missing model is the join's refusal.
            _ => {}
        }
        // C4.
        match s.enumeration.as_deref() {
            Some("complete") => {}
            Some(e) => fail(report, "C4", format!("the specification is `{e}`, not `complete`")),
            // A missing enumeration is the join's refusal.
            None => {}
        }
        // C13, when both sides' tags are known.
        if !s.tags_known || !i.tags_known {
            return;
        }
        for (tag, sa) in &s.tags {
            match i.tags.get(tag) {
                Some(ia) if ia != sa => {
                    let t = crate::conformance::interchange::json_string(tag);
                    let mixed = match (mixed(sa), mixed(ia)) {
                        (true, true) => Some("the specification and the implementation"),
                        (true, false) => Some("the specification"),
                        (false, true) => Some("the implementation"),
                        (false, false) => None,
                    };
                    let suffix = mixed
                        .map(|side| format!("; {t} is used with and without fields in {side} (C13u)"))
                        .unwrap_or_default();
                    fail(
                        report,
                        "C13",
                        format!(
                            "the tag {t} has the field arities {sa:?} in the specification and {ia:?} \
                             in the implementation{suffix}"
                        ),
                    )
                }
                Some(_) => {}
                None => report.warnings.push(PairingItem {
                    row: "C13",
                    what: format!(
                        "the tag {} (arities {sa:?}) occurs only in the specification; the \
                         implementation never sends it, which the join does not count against it",
                        crate::conformance::interchange::json_string(tag)
                    ),
                }),
            }
        }
        for (tag, ia) in &i.tags {
            if !s.tags.contains_key(tag) {
                report.warnings.push(PairingItem {
                    row: "C13",
                    what: format!(
                        "the tag {} (arities {ia:?}) occurs only in the implementation; the join \
                         reports the lines that carry it as uncovered",
                        crate::conformance::interchange::json_string(tag)
                    ),
                });
            }
        }
    }

    /// Whether an arity set holds 0 together with a positive arity (C13u).
    fn mixed(arities: &BTreeSet<usize>) -> bool {
        arities.contains(&0) && arities.iter().any(|&a| a > 0)
    }

    /// C13u on one file: a warning per tag written both with and without fields
    /// (SPEC.md §4's encoded-name rule), `side` naming the file's role.
    fn unit_fields(side: &Side, name: &str, report: &mut PairingReport) {
        for (tag, arities) in side.tags.iter().filter(|(_, a)| mixed(a)) {
            report.warnings.push(PairingItem {
                row: "C13u",
                what: format!(
                    "the tag {} has the field arities {arities:?} in the {name}: one encoded name is \
                     written both with and without fields, which §4 forbids; rename one of the elements",
                    crate::conformance::interchange::json_string(tag)
                ),
            });
        }
    }

    fn read_side(
        path: &Path,
        opts: PairingOpts,
        report: &mut PairingReport,
        keep: bool,
    ) -> Result<(Side, Option<ReadFile>), JoinError> {
        let at = |line: Option<usize>, what: String| {
            JoinError(match line {
                Some(n) => format!("{}: line {n}: {what}", path.display()),
                None => format!("{}: {what}", path.display()),
            })
        };
        let file = fs::File::open(path).map_err(|e| at(None, e.to_string()))?;
        let mut lines = BufReader::new(file).lines();
        let first = match lines.next() {
            Some(l) => l.map_err(|e| at(None, e.to_string()))?,
            None => return Err(at(None, "the file is empty".into())),
        };
        let head: Value =
            serde_json::from_str(&first).map_err(|e| at(Some(1), format!("the header is not JSON: {e}")))?;
        let Value::Object(h) = head else {
            return Err(at(Some(1), "the header is not a JSON object".into()));
        };
        let fail = |r: &mut PairingReport, row, what: String| {
            r.failures.push(PairingItem { row, what: format!("{}: {what}", path.display()) })
        };
        let warn = |r: &mut PairingReport, row, what: String| {
            r.warnings.push(PairingItem { row, what: format!("{}: {what}", path.display()) })
        };
        // A header the reader refuses stops the check with the reader's own
        // refusal: the file's rows and the other file are not checked, so no C13
        // warning follows from a file whose lines were never read.
        let head = crate::conformance::interchange::header_of(&first).map_err(|e| at(Some(1), e))?;
        // A list of strings, else `None` (malformed: the join's refusal).
        let names = |key: &str, report: &mut PairingReport| -> Option<Vec<String>> {
            let Some(Value::Array(items)) = h.get(key) else {
                return None;
            };
            let out: Option<Vec<String>> = items.iter().map(|x| x.as_str().map(str::to_owned)).collect();
            let out = out?;
            if out.windows(2).any(|w| w[0].as_bytes() >= w[1].as_bytes()) {
                fail(
                    report,
                    "C2",
                    format!("line 1: the `{key}` list {out:?} is not byte-sorted with distinct names"),
                );
            }
            Some(out)
        };
        let visible = names("visible", report);
        let roles = names("roles", report);
        let string = |k: &str| h.get(k).and_then(Value::as_str).map(str::to_owned);
        let mut out = Side {
            visible,
            roles,
            model: string("model"),
            enumeration: string("enumeration"),
            tags: BTreeMap::new(),
            tags_known: true,
        };
        let sorted = sorted_names(out.visible.as_deref().unwrap_or(&[]));

        // The lines: C6, C10, C13 and C13u (their tags), C18.
        // Each line's key → the number of the first line with it (`CJ-MEM` (c):
        // kept lines' keys are not copied into it).
        let mut seen = SeenKeys::default();
        // `CJ-MEM` (a): the lines as the join's reader reads them, while every line
        // has parsed (`kept_ok`).
        let mut kept: Vec<(usize, String, crate::conformance::compact::CompactSummary)> = Vec::new();
        let mut kept_ns: Vec<Option<u64>> = Vec::new();
        let mut kept_ok = keep;
        let mut last: Option<(usize, String)> = None;
        for (k, l) in lines.enumerate() {
            let number = k + 2;
            let l = l.map_err(|e| at(Some(number), e.to_string()))?;
            let v: Value = serde_json::from_str(&l).map_err(|e| at(Some(number), format!("not JSON: {e}")))?;
            let Value::Object(m) = &v else {
                return Err(at(Some(number), "the line is not a JSON object".into()));
            };
            // C10.
            if let Some(Value::Array(cs)) = m.get("counts") {
                if let Some(c) = cs.iter().filter_map(Value::as_u64).find(|&c| c > COUNT_MAX) {
                    fail(
                        report,
                        "C10",
                        format!("line {number}: the count {c} is out of bounds (both readers accept counts up to 2^31-1)"),
                    );
                } else if let Some(c) =
                    cs.iter().filter_map(Value::as_u64).find(|&c| opts.decide && c > DECIDE_COUNT_MAX)
                {
                    warn(
                        report,
                        "C10",
                        format!(
                            "line {number}: the count {c} exceeds 65535; --decide refuses the join if it \
                             classifies this line"
                        ),
                    );
                }
            }
            if let Some(Value::Object(wm)) = m.get("words") {
                for (n, w) in wm {
                    if let Value::Array(obs) = w {
                        if obs.len() as u64 > WORD_MAX {
                            fail(
                                report,
                                "C10",
                                format!("line {number}: the word of `{n}` has {} events (at most 2^31-1)", obs.len()),
                            );
                        }
                    }
                }
            }
            // C13, C13u and C18 only from a line the reader accepts.
            let parsed = parse_line_n(&l, &sorted);
            if parsed.is_ok() {
                if let Some(Value::Object(wm)) = m.get("words") {
                    for obs in wm.values().filter_map(Value::as_array) {
                        for x in obs.iter().filter_map(Value::as_object).flat_map(|om| om.values()) {
                            walk(x, &mut out.tags, &mut |what| {
                                warn(report, "C18", format!("line {number}: {what}"))
                            });
                        }
                    }
                }
            }
            // C6, on the normal form when the line parses, else on its text.
            let (key, summary) = match parsed {
                Ok((mut key, summary, n)) => {
                    key.shrink_to_fit();
                    (key, Some((summary, n)))
                }
                Err(_) => {
                    kept_ok = false;
                    (l, None)
                }
            };
            if opts.merge {
                if let Some((prev, pkey)) = &last {
                    match key.as_bytes().cmp(pkey.as_bytes()) {
                        std::cmp::Ordering::Equal => {
                            fail(report, "C6", format!("line {number} repeats line {prev}"))
                        }
                        std::cmp::Ordering::Less => fail(
                            report,
                            "C6",
                            format!("line {number} precedes line {prev} in byte order (--merge needs sorted files)"),
                        ),
                        std::cmp::Ordering::Greater => {}
                    }
                }
                last = Some((number, key));
            } else if let Some(prev) = seen.check(&key, |i| (kept[i].0, kept[i].1.as_str())) {
                fail(report, "C6", format!("line {number} repeats line {prev}"));
            } else {
                match summary {
                    Some((summary, n)) if kept_ok => {
                        if !seen.add_indexed(&key, kept.len()) {
                            seen.add_owned(key.clone(), number);
                        }
                        kept.push((number, key, summary));
                        kept_ns.push(n);
                    }
                    _ => seen.add_owned(key, number),
                }
            }
        }
        let file = kept_ok.then(|| ReadFile { head, lines: kept, ns: kept_ns });
        Ok((out, file))
    }

    /// Records every tag of `v` with its arity, and warns about tags that name an
    /// identity type (C18).
    pub(super) fn walk(v: &Value, tags: &mut BTreeMap<String, BTreeSet<usize>>, c18: &mut dyn FnMut(String)) {
        match v {
            Value::Array(items) => {
                for x in items {
                    walk(x, tags, c18);
                }
            }
            Value::Object(m) => {
                if let (Some(Value::String(t)), Some(Value::Array(f))) = (m.get("t"), m.get("f")) {
                    if t == "ThreadId" || t == "Tid" {
                        c18(format!(
                            "a value is tagged {}, the name of an identity type; if it is a process \
                             identity, the programs must send its role name instead",
                            crate::conformance::interchange::json_string(t)
                        ));
                    }
                    tags.entry(t.clone()).or_default().insert(f.len());
                    for x in f {
                        walk(x, tags, c18);
                    }
                }
            }
            _ => {}
        }
    }
}
/// `{"t":T,"f":[fields]}`.
fn op_tv(t: &str, fields: &[&str]) -> String {
    format!(r#"{{"t":{},"f":[{}]}}"#, crate::conformance::interchange::json_string(t), fields.join(","))
}
fn op_s(v: &str) -> String {
    format!(r#"{{"s":{v}}}"#)
}
fn op_r(v: &str) -> String {
    format!(r#"{{"r":{v}}}"#)
}
/// A line over `a`, `b` (the `AB` header) in the writers' form: the two
/// words' observations and the counts, as given.
fn op_line(a: &[String], b: &[String], counts: &[u64]) -> String {
    let cs: Vec<String> = counts.iter().map(u64::to_string).collect();
    format!(
        r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{}],"b":[{}]}},"counts":[{}]}}"#,
        a.join(","),
        b.join(","),
        cs.join(",")
    )
}

/// `check_pairing` and `check_pairing_keep` (keep true) on `sp`, `ip` against
/// the old check (`op_old`): the same report text or the same refusal; with
/// keep, the same report, a `PreRead` exactly when the old check gives one
/// (never under `--merge`), equal to `read_file` and to the old `PreRead`.
/// Returns the report text (`ERR <refusal>` for a refusal).
fn op_both(what: &str, sp: &Path, ip: &Path, merge: bool, decide: bool) -> String {
    use crate::conformance::interchange::JoinError;
    use crate::conformance::pairing::{check_pairing, check_pairing_keep, PairingOpts};
    let text = |r: Result<String, JoinError>| match r {
        Ok(s) => s,
        Err(e) => format!("ERR {}", e.0),
    };
    let what = format!("{what} merge={merge} decide={decide}");
    let new = text(check_pairing(sp, ip, PairingOpts { merge, decide }).map(|r| r.render()));
    let old = text(op_old::check_pairing(sp, ip, op_old::PairingOpts { merge, decide }).map(|r| r.render()));
    assert_eq!(new, old, "conformance: ONE-PARSE: {what}: the report");
    let kn = check_pairing_keep(sp, ip, PairingOpts { merge, decide }, true);
    let ko = op_old::check_pairing_keep(sp, ip, op_old::PairingOpts { merge, decide }, true);
    match (kn, ko) {
        (Ok((rn, pn)), Ok((ro, po))) => {
            assert_eq!(rn.render(), new, "conformance: ONE-PARSE: {what}: keep's report");
            assert_eq!(ro.render(), new, "conformance: ONE-PARSE: {what}: the old keep's report");
            assert_eq!(pn.is_some(), po.is_some(), "conformance: ONE-PARSE: {what}: a PreRead");
            assert!(!merge || pn.is_none(), "conformance: ONE-PARSE: {what}: no PreRead under --merge");
            if let (Some(pn), Some(po)) = (pn, po) {
                cjm_same_file(&what, &pn.spec, sp);
                cjm_same_file(&what, &pn.imp, ip);
                assert_eq!(cjm_render(&Ok(pn.spec)), cjm_render(&Ok(po.spec)), "conformance: ONE-PARSE: {what}: spec PreRead");
                assert_eq!(cjm_render(&Ok(pn.imp)), cjm_render(&Ok(po.imp)), "conformance: ONE-PARSE: {what}: impl PreRead");
            }
        }
        (Err(a), Err(b)) => {
            assert_eq!(a.0, b.0, "conformance: ONE-PARSE: {what}: keep's refusal");
            assert_eq!(format!("ERR {}", a.0), new, "conformance: ONE-PARSE: {what}: keep's refusal");
        }
        (a, b) => panic!(
            "conformance: ONE-PARSE: {what}: keep: new {:?}, old {:?}",
            a.map(|x| x.0.render()),
            b.map(|x| x.0.render())
        ),
    }
    new
}

/// Added by the tester (feat/pairing-oneparse, `ONE-PARSE`). The pairing
/// report against the old check (`op_old`, e228278's `pairing.rs`) on crafted
/// pairs under `AB`, for each of plain, `--merge`, `--decide` and both (and
/// `check_pairing_keep`'s `PreRead`, see `op_both`); and, for each pair, the
/// plain and `--decide` reports derived by hand from the old code
/// (e228278 pairing.rs:392-437 C10 on the raw line, then :438-449 C13/C18
/// only for a line `parse_line_n` accepts, walking words in map (byte) order,
/// each value pre-order :487-511; :146-180 the order of the rows: spec, impl,
/// C13u spec, C13u impl, compare). Cases: C18 tags nested in fields and
/// lists, several per line, in both words; a word of 65536 events (U32
/// counts) whose count 65536 warns under `--decide` before the line's C18; a
/// word of 300 (U16); lines refused after some tags were reported (at the
/// first observation, a later one, inside nested fields, in the second word,
/// after the whole parse: the writers' form and a count above the word);
/// a tag first seen in a refused line, then accepted; a known arity-1 tag
/// given arity 0 (and a new tag given two arities, one twice) in a refused
/// line; C10 on refused lines' raw counts; a line that is not JSON and one
/// that is not an object, on either side. Failing directions: a refused
/// line's tags kept (C13/C13u move, a spec-only warning appears), C18 from a
/// refused line, C18 before C10, a tag in a list missed, post-order tags.
#[test]
fn op_pairing_report_equals_the_old_check() {
    let dir = scratch("op-pairing");
    let thr1 = op_tv("ThreadId", &["1"]);
    let tid0 = op_tv("Tid", &[]);
    let tid2 = op_tv("Tid", &["2"]);
    // Accepted lines.
    let c18_line = op_line(&[op_s(&op_tv("M", &[&thr1, &format!("[{tid0}]")]))], &[op_r(&tid2)], &[0, 1]);
    let multi = op_line(
        &[op_s(&op_tv("Tid", &["9"])), op_s(&format!("[{},5]", op_tv("ThreadId", &[])))],
        &[],
        &[0, 0],
    );
    let zed = op_line(&[op_s(&op_tv("Zed", &["1"]))], &[op_r("1")], &[0, 1]);
    let okl = op_line(&[op_s(&op_tv("Acq", &["0"]))], &[op_r(&op_tv("Acq", &["0"]))], &[0, 1]);
    let tid1 = op_line(&[op_s(&op_tv("Tid", &["1"]))], &[op_r("1")], &[0, 1]);
    let s1 = op_line(&[op_s(&op_tv("S", &["1"]))], &[op_r("1")], &[0, 1]);
    let ak = op_line(&[op_s(&op_tv("K", &["3", "4"]))], &[op_r("1")], &[0, 1]);
    // 65536 sends, then a receive after all of them: U32 counts, the count 65536.
    let big = {
        let mut cs = vec![0u64; 65536];
        cs.push(65536);
        op_line(&vec![op_s("1"); 65536], &[op_r(&op_tv("W", &[&tid0]))], &cs)
    };
    let mid = {
        let mut cs = vec![0u64; 300];
        cs.push(300);
        op_line(&vec![op_s("2"); 300], &[op_r("2")], &cs)
    };
    // Refused lines, each after some of its tags were reported.
    let r1 = op_line(&[op_s(&op_tv("X", &["1", "null"]))], &[op_r("1")], &[0, 1]);
    let r2 = op_line(
        &[op_s(&op_tv("Y", &[])), op_s(&op_tv("Z", &[&op_tv("W", &[&tid0]), "1.5"]))],
        &[],
        &[0, 0],
    );
    let r2b = op_line(&[op_s(&thr1)], &[op_r(&op_tv("P", &[&op_tv("Q", &["null"])]))], &[0, 1]);
    let r3a = c18_line.replace("\"counts\":[0,1]", "\"counts\": [0,1]");
    let r3b = op_line(&[op_s(&thr1)], &[op_r(&tid2)], &[0, 2147483648]);
    let r4 = op_line(
        &[op_s(&format!("[{},{},{},{}]", op_tv("S", &[]), op_tv("N", &[]), op_tv("N", &["7"]), op_tv("N", &[])))],
        &[op_r("null")],
        &[0, 5],
    );
    let rk = op_line(&[op_s(&format!("[{},{}]", op_tv("K", &["1", "2"]), op_tv("K", &[])))], &[op_r("1")], &[0, 9]);
    let rk0 = op_line(&[op_s(&op_tv("K", &[]))], &[op_r("1")], &[0, 9]);
    let rc1 = r#"{"counts":["x",70000,2147483648,-1]}"#.to_owned();
    let rc2 = r#"{"counts":[-5,70000,3]}"#.to_owned();
    let rc3 = r#"{"counts":[18446744073709551616,70000]}"#.to_owned();
    let rc4 = r#"{"statuses":{},"words":{"a":[1,2,3],"b":{}},"counts":[65536]}"#.to_owned();
    // Every accepted line is accepted and every refused one refused.
    {
        use crate::conformance::interchange::parse_line_n;
        let names = ["a".to_owned(), "b".to_owned()];
        for l in [&c18_line, &multi, &zed, &okl, &tid1, &s1, &ak, &big, &mid] {
            assert!(parse_line_n(l, &names).is_ok(), "conformance: ONE-PARSE: accepted: {:.200}", l);
        }
        for l in [&r1, &r2, &r2b, &r3a, &r3b, &r4, &rk, &rk0, &rc1, &rc2, &rc3, &rc4] {
            assert!(parse_line_n(l, &names).is_err(), "conformance: ONE-PARSE: refused: {l}");
        }
    }
    let c18 = |n: usize, t: &str| {
        format!(
            "pairing: warning: C18: {{F}}: line {n}: a value is tagged \"{t}\", the name of an identity type; \
             if it is a process identity, the programs must send its role name instead\n"
        )
    };
    let c13u = |t: &str, ar: &str, side: &str| {
        format!(
            "pairing: warning: C13u: the tag \"{t}\" has the field arities {ar} in the {side}: one encoded name is \
             written both with and without fields, which §4 forbids; rename one of the elements\n"
        )
    };
    let impl_only = |t: &str, ar: &str| {
        format!(
            "pairing: warning: C13: the tag \"{t}\" (arities {ar}) occurs only in the implementation; the join \
             reports the lines that carry it as uncovered\n"
        )
    };
    let c10_warn = |n: usize, c: u64| {
        format!(
            "pairing: warning: C10: {{F}}: line {n}: the count {c} exceeds 65535; --decide refuses the join if it \
             classifies this line\n"
        )
    };
    let c10_fail = |n: usize, c: u64| {
        format!("pairing: C10: {{F}}: line {n}: the count {c} is out of bounds (both readers accept counts up to 2^31-1)\n")
    };
    let sp = |x: String| x.replace("{F}", "{S}");
    let ip = |x: String| x.replace("{F}", "{I}");
    // (name, spec lines, impl lines, plain report, --decide report); `{S}`,
    // `{I}` the files; `None` for --decide: as plain.
    let c18_report = [
        "pairing: C13: the tag \"ThreadId\" has the field arities {0, 1} in the specification and {1} in the \
         implementation; \"ThreadId\" is used with and without fields in the specification (C13u)\n"
            .to_owned(),
        sp(c18(2, "ThreadId")),
        sp(c18(2, "Tid")),
        sp(c18(2, "Tid")),
        sp(c18(3, "Tid")),
        sp(c18(3, "ThreadId")),
        ip(c18(2, "ThreadId")),
        ip(c18(2, "Tid")),
        ip(c18(2, "Tid")),
        c13u("ThreadId", "{0, 1}", "specification"),
        c13u("Tid", "{0, 1}", "specification"),
        c13u("Tid", "{0, 1}", "implementation"),
        impl_only("Zed", "{1}"),
        "pairing: failed (1 checks)\n".to_owned(),
    ]
    .concat();
    let big_plain = [sp(c18(2, "Tid")), ip(c18(2, "Tid")), "pairing: ok\n".to_owned()].concat();
    let big_decide = [
        sp(c10_warn(2, 65536)),
        sp(c18(2, "Tid")),
        ip(c10_warn(2, 65536)),
        ip(c18(2, "Tid")),
        "pairing: ok\n".to_owned(),
    ]
    .concat();
    let whole = [sp(c10_fail(3, 2147483648)), impl_only("Acq", "{1}"), "pairing: failed (1 checks)\n".to_owned()].concat();
    let rc_plain = [sp(c10_fail(3, 2147483648)), "pairing: failed (1 checks)\n".to_owned()].concat();
    let rc_decide = [
        sp(c10_fail(3, 2147483648)),
        sp(c10_warn(4, 70000)),
        sp(c10_warn(5, 70000)),
        sp(c10_warn(6, 65536)),
        "pairing: failed (1 checks)\n".to_owned(),
    ]
    .concat();
    let ok = "pairing: ok\n".to_owned();
    let x1 = op_line(&[op_s(&op_tv("X", &["1"]))], &[op_r("1")], &[0, 1]);
    let not_json = r#"{"statuses":{"a":"done","b":"done"},"words":{"a":[{"s":{"t":"ThreadId","f":[1]}}"#.to_owned();
    let v = |ls: &[&String]| -> Vec<String> { ls.iter().map(|l| (*l).clone()).collect() };
    type Case = (&'static str, Vec<String>, Vec<String>, String, Option<String>);
    let mut cases: Vec<Case> = vec![
        ("c18", v(&[&c18_line, &multi]), v(&[&c18_line, &zed]), c18_report, None),
        ("big", v(&[&big, &mid]), v(&[&big]), big_plain, Some(big_decide)),
        // X(2) reported, then `null` refused: X stays implementation-only.
        ("undo-first", v(&[&okl, &r1]), v(&[&okl, &x1]), [impl_only("X", "{1}"), ok.clone()].concat(), None),
        // Y, Z, W, Tid(0) at the second observation; ThreadId, P, Q in the
        // second word: none recorded, no C18 for lines 2 and 4.
        (
            "undo-later-nested",
            v(&[&r2, &tid1, &r2b]),
            v(&[&tid1]),
            [sp(c18(3, "Tid")), ip(c18(2, "Tid")), ok.clone()].concat(),
            None,
        ),
        // Every tag reported, then the writers' form (line 2) or a count above
        // its word (line 3, also C10) refuses the line.
        ("undo-whole-line", v(&[&r3a, &r3b]), v(&[&okl]), whole.clone(), Some(whole)),
        // S{1} known, S() in a refused line; N() twice and N(7), new.
        ("undo-known-arity", v(&[&s1, &r4]), v(&[&s1]), ok.clone(), None),
        // K(2) and K() first in a refused line, K(2) accepted, K() refused.
        ("undo-then-accepted", v(&[&rk, &ak, &rk0]), v(&[&ak]), ok.clone(), None),
        ("refused-c10", v(&[&okl, &rc1, &rc2, &rc3, &rc4]), v(&[&okl]), rc_plain, Some(rc_decide)),
    ];
    // Refusals: their text and line, on either side (`{S}`/`{I}` and the
    // serde text are checked by prefix below).
    let refusals: Vec<(&'static str, Vec<String>, Vec<String>, String)> = vec![
        ("not-json-spec", v(&[&okl, &not_json]), v(&[&okl]), "ERR {S}: line 3: not JSON: ".into()),
        ("not-json-impl", v(&[&c18_line]), v(&[&r1, &not_json]), "ERR {I}: line 3: not JSON: ".into()),
        ("not-object-list", v(&[&okl]), v(&[&okl, &"[1,2]".to_owned()]), "ERR {I}: line 3: the line is not a JSON object".into()),
        ("not-object-string", v(&[&r2, &"\"s\"".to_owned()]), v(&[&okl]), "ERR {S}: line 3: the line is not a JSON object".into()),
        ("not-object-null", v(&[&okl]), v(&[&"null".to_owned()]), "ERR {I}: line 2: the line is not a JSON object".into()),
        ("not-object-number", v(&[&"7".to_owned(), &okl]), v(&[&okl]), "ERR {S}: line 2: the line is not a JSON object".into()),
    ];
    for (name, s, i, want) in refusals {
        cases.push((name, s, i, want.clone(), Some(want)));
    }
    let mut seen = 0;
    for (name, s, i, plain, decide) in &cases {
        let spath = file(&dir, &format!("{name}-spec.jsonl"), AB, s.as_slice());
        let ipath = file(&dir, &format!("{name}-impl.jsonl"), AB, i.as_slice());
        let fill = |x: &str| x.replace("{S}", &spath.display().to_string()).replace("{I}", &ipath.display().to_string());
        for merge in [false, true] {
            for d in [false, true] {
                let got = op_both(name, &spath, &ipath, merge, d);
                seen += 1;
                // The hand-derived reports, without --merge (some files are
                // not in byte order: --merge adds C6 rows the oracle covers).
                if merge {
                    continue;
                }
                let want = fill(if d { decide.as_ref().unwrap_or(plain) } else { plain });
                if want.starts_with("ERR ") && !want.ends_with("object") {
                    assert!(got.starts_with(&want), "conformance: ONE-PARSE: {name} merge={merge} decide={d}: got {got:?}, want prefix {want:?}");
                } else {
                    assert_eq!(got, want, "conformance: ONE-PARSE: {name} merge={merge} decide={d}");
                }
            }
        }
    }
    assert_eq!(seen, 14 * 4);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A line over `a`, `b`, `c` in the writers' form.
fn op_line3(a: &[String], b: &[String], c: &[String], counts: &[u64]) -> String {
    let cs: Vec<String> = counts.iter().map(u64::to_string).collect();
    format!(
        r#"{{"statuses":{{"a":"done","b":"done","c":"done"}},"words":{{"a":[{}],"b":[{}],"c":[{}]}},"counts":[{}]}}"#,
        a.join(","),
        b.join(","),
        c.join(","),
        cs.join(",")
    )
}

/// `parse_line_scan` with a recording hook and `lens` (pre-filled, so that
/// the clearing shows), and the outcome as text.
fn op_scan(text: &str, names: &[String]) -> (Vec<(String, usize)>, Vec<usize>, String) {
    use crate::conformance::interchange::parse_line_scan;
    let mut calls = Vec::new();
    let mut lens = vec![99, 98];
    let r = parse_line_scan(text, names, &mut |t: &str, a: usize| calls.push((t.to_owned(), a)), Some(&mut lens));
    let out = match r {
        Ok((key, summary, n)) => format!("OK {key} {summary:?} {n:?}"),
        Err(e) => format!("ERR {e}"),
    };
    (calls, lens, out)
}

/// `parse_line_n`'s outcome as text (as `op_scan`).
fn op_parse_n(text: &str, names: &[String]) -> String {
    match crate::conformance::interchange::parse_line_n(text, names) {
        Ok((key, summary, n)) => format!("OK {key} {summary:?} {n:?}"),
        Err(e) => format!("ERR {e}"),
    }
}

/// Added by the tester (feat/pairing-oneparse, `ONE-PARSE`).
/// `parse_line_scan` on lines over `a`, `b`, `c`: the hook's calls (tag,
/// arity) are every `{t, f}` of the observations, words in `names` order,
/// observations in order, each value in pre-order — an object before its
/// fields, through lists (derived by hand from the line); `lens` is cleared
/// and gets each word's length in `names` order ([3, 0, 1]); the outcome
/// (key, summary, `n`) equals `parse_line_n`'s, with and without `n`, and
/// with a no-op hook and no `lens`. On a refusal the calls and lengths are
/// those of the prefix the parser reached (derived by hand: at a field of the
/// first value, in the last word, at a word that is not an array, at the
/// counts after every word, before the words), and the refusal's text is
/// `parse_line_n`'s. Failing directions: post-order calls, a list's tags
/// skipped, `lens` in another order or not cleared.
#[test]
fn op_parse_line_scan_tags_lens_and_prefix() {
    use crate::conformance::interchange::parse_line_scan;
    let names = ["a".to_owned(), "b".to_owned(), "c".to_owned()];
    let p = |r: &str| op_tv("P", &[&op_tv("Q", &["1"]), &format!("[{}]", op_tv("R", &[r].iter().copied().filter(|x| !x.is_empty()).collect::<Vec<_>>()))]);
    let c_word = |v: &str| vec![op_s(&format!("[{},[{}]]", op_tv("T", &[]), op_tv("U", &[&op_tv("V", &[v])])))];
    let a_word = |r: &str| vec![op_s(&p(r)), op_r("null"), op_r(&op_tv("S", &["2"]))];
    let counts = [0, 1, 0, 0, 0, 1, 3, 0];
    let line = op_line3(&a_word(""), &[], &c_word("1"), &counts);
    let all: Vec<(String, usize)> =
        [("P", 2), ("Q", 1), ("R", 0), ("S", 1), ("T", 0), ("U", 1), ("V", 1)].map(|(t, a)| (t.to_owned(), a)).to_vec();
    let (calls, lens, out) = op_scan(&line, &names);
    assert!(out.starts_with("OK "), "conformance: ONE-PARSE: {out}");
    assert_eq!(calls, all, "conformance: ONE-PARSE: the hook's calls");
    assert_eq!(lens, vec![3, 0, 1], "conformance: ONE-PARSE: lens");
    assert_eq!(out, op_parse_n(&line, &names), "conformance: ONE-PARSE: as parse_line_n");
    let with_n = format!("{},\"n\":5}}", &line[..line.len() - 1]);
    let (calls_n, lens_n, out_n) = op_scan(&with_n, &names);
    assert!(out_n.ends_with(" Some(5)"), "conformance: ONE-PARSE: {out_n}");
    assert_eq!((calls_n, lens_n, out_n.clone()), (all.clone(), vec![3, 0, 1], op_parse_n(&with_n, &names)));
    // A no-op hook and no lens.
    let plain = match parse_line_scan(&with_n, &names, &mut |_, _| {}, None) {
        Ok((key, summary, n)) => format!("OK {key} {summary:?} {n:?}"),
        Err(e) => format!("ERR {e}"),
    };
    assert_eq!(plain, out_n, "conformance: ONE-PARSE: a no-op hook");
    // Refusals: (what, line, calls, lens, the refusal's text).
    let pre = |k: usize| all[..k].to_vec();
    let cases: Vec<(&str, String, Vec<(String, usize)>, Vec<usize>, &str)> = vec![
        ("a field of the first value", op_line3(&a_word("null"), &[], &c_word("1"), &counts),
            vec![("P".into(), 2), ("Q".into(), 1), ("R".into(), 1)], vec![3], "ERR `null` other than ⊥ is invalid"),
        ("the last word", op_line3(&a_word(""), &[], &c_word("1.5"), &counts), pre(7), vec![3, 0, 1],
            "ERR a number other than an integer within signed 64 bits is invalid"),
        ("a word that is not an array", line.replace("\"b\":[]", "\"b\":{}"), pre(4), vec![3],
            "ERR the word of `b` is not an array"),
        ("the counts", op_line3(&a_word(""), &[], &c_word("1"), &[0, 1, 0, 0, 0, 1, 9, 0]), pre(7), vec![3, 0, 1],
            "ERR a count 9 exceeds the length 3 of `a`'s word"),
        ("the writers' form", line.replace("\"counts\":[", "\"counts\": ["), pre(7), vec![3, 0, 1],
            "ERR the line is not in the form the writers emit"),
        ("an unknown key", line.replacen('{', "{\"x\":0,", 1), vec![], vec![], "ERR unknown key `x`"),
        ("not JSON", line[..line.len() - 1].to_owned(), vec![], vec![], "ERR not JSON: "),
        ("not an object", "[1]".to_owned(), vec![], vec![], "ERR the line is not a JSON object"),
    ];
    for (what, l, want_calls, want_lens, want) in cases {
        let (calls, lens, out) = op_scan(&l, &names);
        assert!(out.starts_with(want), "conformance: ONE-PARSE: {what}: {out}");
        assert_eq!(out, op_parse_n(&l, &names), "conformance: ONE-PARSE: {what}: as parse_line_n");
        assert_eq!(calls, want_calls, "conformance: ONE-PARSE: {what}: calls");
        assert_eq!(lens, want_lens, "conformance: ONE-PARSE: {what}: lens");
    }
}

/// `normal_value` before `ONE-PARSE` (e228278 interchange.rs:1435-1475),
/// copied: the oracle of `normal_value` now that it goes through
/// `normal_value_with`.
fn op_old_normal_value(v: &Value) -> Result<String, String> {
    use crate::conformance::interchange::json_string;
    let invalid = |what: &str| format!("{what} is invalid in format version 1");
    match v {
        Value::Number(n) => match n.as_i64() {
            Some(i) => Ok(i.to_string()),
            None => Err(invalid("a number other than an integer within signed 64 bits")),
        },
        Value::Object(m) => {
            let (Some(Value::String(tag)), Some(Value::Array(fields)), 2) = (m.get("t"), m.get("f"), m.len()) else {
                return Err(invalid("an object other than {\"t\":…,\"f\":[…]}"));
            };
            let mut out = format!("{{\"t\":{},\"f\":[", json_string(tag));
            for (i, x) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&op_old_normal_value(x)?);
            }
            out.push_str("]}");
            Ok(out)
        }
        Value::Null => Err(invalid("`null` other than ⊥")),
        Value::String(s) => Ok(json_string(s)),
        Value::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
        Value::Array(items) => {
            let mut out = String::from("[");
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&op_old_normal_value(x)?);
            }
            out.push(']');
            Ok(out)
        }
    }
}

/// Added by the tester (feat/pairing-oneparse, `ONE-PARSE`). `normal_value`
/// against the old one (`op_old_normal_value`) on accepted and refused
/// values (integers at the i64 bounds and past them, floats, escapes, `null`
/// at depth, objects with other keys or key types, `f` not a list); and,
/// for every value, the tags `parse_line_scan`'s hook reports for a line
/// sending it against the old `walk` (e228278 pairing.rs:487-511) on the
/// same value when the line is accepted: the same tag → arity sets, and the
/// same C18 sequence. Failing directions: a changed normal form or refusal
/// text, a tag the hook misses or adds.
#[test]
fn op_normal_value_and_the_hook_equal_the_old() {
    use crate::conformance::interchange::{normal_value, parse_line_scan};
    use std::collections::BTreeMap;
    let values = [
        "0", "-9223372036854775808", "9223372036854775807", "9223372036854775808", "-9223372036854775809",
        "1.5", "1e3", "-0", r#""a\"b\u00e9\n""#, r#""a\"bé\n""#, "true", "false", "null", "[]", "[1,[2,[3]]]", "[1,null]",
        r#"{"t":"A","f":[]}"#, r#"{"f":[1],"t":"A"}"#, r#"{"t":"A","f":[1],"x":2}"#, r#"{"t":1,"f":[]}"#,
        r#"{"t":"A","f":{}}"#, r#"{"t":"A"}"#, "{}",
        r#"{"t":"A","f":[{"t":"B","f":[null]}]}"#, r#"[{"t":"A","f":[]},1.5]"#,
        r#"{"t":"Tid","f":[{"t":"ThreadId","f":[[{"t":"Tid","f":[]}],{"t":"A","f":[1,2]}]},[{"t":"ThreadId","f":[]}]]}"#,
        r#"[[{"t":"Tid","f":[1]}],{"t":"A","f":[[],[{"t":"A","f":[]}]]}]"#,
    ];
    let names = ["a".to_owned(), "b".to_owned()];
    let mut accepted = 0;
    for text in values {
        let v: Value = serde_json::from_str(text).unwrap();
        assert_eq!(normal_value(&v), op_old_normal_value(&v), "conformance: ONE-PARSE: normal_value {text}");
        let line = op_line(&[op_s(text)], &[], &[0]);
        let mut calls: Vec<(String, usize)> = Vec::new();
        let r = parse_line_scan(&line, &names, &mut |t: &str, a: usize| calls.push((t.to_owned(), a)), None);
        if r.is_err() {
            continue;
        }
        accepted += 1;
        let mut tags: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut c18 = Vec::new();
        op_old::walk(&v, &mut tags, &mut |w| c18.push(w));
        let mut got: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        for (t, a) in &calls {
            got.entry(t.clone()).or_default().insert(*a);
        }
        assert_eq!(got, tags, "conformance: ONE-PARSE: tags of {text}");
        let got18: Vec<String> = calls
            .iter()
            .filter(|(t, _)| t == "ThreadId" || t == "Tid")
            .map(|(t, _)| {
                format!(
                    "a value is tagged {}, the name of an identity type; if it is a process \
                     identity, the programs must send its role name instead",
                    crate::conformance::interchange::json_string(t)
                )
            })
            .collect();
        assert_eq!(got18, c18, "conformance: ONE-PARSE: C18 of {text}");
    }
    // Derived: a line is accepted when the value is valid and already in its
    // normal form (the writers' form): 0 and the two i64 bounds (not `-0`,
    // written `0`), the string with `é` unescaped (serde_json's escaping),
    // the booleans, `[]`, `[1,[2,[3]]]`, `{"t":"A","f":[]}` (not `f` before
    // `t`), and the two last values: 11.
    assert_eq!(accepted, 11, "conformance: ONE-PARSE: accepted values");
}
