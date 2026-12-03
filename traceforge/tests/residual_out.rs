//! `conf-join --residual-out FILE`, tested from the note and from
//! `JoinReport::write_residual`'s doc, not from the code's output. The residual file is JSON lines,
//! version 1: a header, one record per uncovered line in the text output's order, then the verdict
//! and counts. The records are compared with the text output of the same run.
//!
//! Hand-written sorted summaries, roles `A` and `B`. The specification:
//! - `serve(k, replies)`: A `s Req(k)`, B `r Req(k)` then `s R(k)` per reply; counts 0;
//!   L1 = serve(1, [Ok]), L2 = serve(2, [Ok]), L3 = serve(3, [Ok, Fail]);
//! - `m(1, [1, 1])`: A `s M(1)`, B `r M(1)`, counts `[1, 1]`.
//!
//! The implementation `three` holds, by hand, one line of each class:
//! - L1: covered;
//! - serve(9, [Ok]): the shape of L1/L2 (word lengths, kinds, statuses), another value: no-slot;
//! - serve(7, [Ok, Ok, Ok]): B has 4 events, no specification line has that shape: no-bucket;
//! - m(1, [0, 1]): the signature of a specification line whose counts `[1, 1]` are not `<=`
//!   `[0, 1]`: not-found.
mod wg_common;

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;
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

fn line_c(a: &[String], b: &[String], counts: &[u8]) -> String {
    let counts: Vec<String> = counts.iter().map(u8::to_string).collect();
    format!(
        "{{\"statuses\":{{\"A\":\"done\",\"B\":\"done\"}},\"words\":{{\"A\":[{}],\"B\":[{}]}},\"counts\":[{}]}}",
        a.join(","),
        b.join(","),
        counts.join(",")
    )
}

fn serve(k: i64, replies: &[&str]) -> String {
    let mut b = vec![obs("r", "Req", k)];
    b.extend(replies.iter().map(|t| obs("s", t, k)));
    let zeros = vec![0; 1 + b.len()];
    line_c(&[obs("s", "Req", k)], &b, &zeros)
}

fn m(k: i64, c: [u8; 2]) -> String {
    line_c(&[obs("s", "M", k)], &[obs("r", "M", k)], &c)
}

/// Writes a sorted file (lines in byte order, as the writers write them).
fn write(dir: &Path, name: &str, enumeration: &str, lines: &[String]) -> PathBuf {
    let mut ls = lines.to_vec();
    ls.sort();
    let p = dir.join(name);
    let mut t = format!("{}\n", head(enumeration));
    for l in &ls {
        t.push_str(l);
        t.push('\n');
    }
    println!("--- {}\n{t}---", p.display());
    std::fs::write(&p, t).unwrap();
    p
}

struct Files {
    dir: PathBuf,
    spec: PathBuf,
    /// L1 and L2: conforms.
    ok: PathBuf,
    /// One line of each class, and L1.
    three: PathBuf,
    /// L1 and L2, `sampled`: no verdict.
    sampled: PathBuf,
}

fn files() -> Files {
    let dir = scratch();
    let spec_lines = [
        serve(1, &["Ok"]),
        serve(2, &["Ok"]),
        serve(3, &["Ok", "Fail"]),
        m(1, [1, 1]),
    ];
    Files {
        spec: write(&dir, "spec.jsonl", "complete", &spec_lines),
        ok: write(
            &dir,
            "ok.jsonl",
            "complete",
            &[serve(1, &["Ok"]), serve(2, &["Ok"])],
        ),
        three: write(
            &dir,
            "three.jsonl",
            "complete",
            &[
                serve(1, &["Ok"]),
                serve(9, &["Ok"]),
                serve(7, &["Ok", "Ok", "Ok"]),
                m(1, [0, 1]),
            ],
        ),
        sampled: write(
            &dir,
            "sampled.jsonl",
            "sampled",
            &[serve(1, &["Ok"]), serve(2, &["Ok"])],
        ),
        dir,
    }
}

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

fn p(x: &Path) -> &str {
    x.to_str().unwrap()
}

const MARK: &str = "--- measurements\n";

/// stdout before the measurement block (which must be there, once).
fn report_part(out: &str) -> &str {
    assert_eq!(out.matches(MARK).count(), 1, "{out}");
    &out[..out.find(MARK).unwrap()]
}

/// The residual file: its lines parsed (each must be one JSON object).
fn read_residual(path: &Path) -> Vec<Value> {
    let text = std::fs::read_to_string(path).unwrap();
    println!("--- residual {}\n{text}---", path.display());
    assert!(text.ends_with('\n'), "the file does not end with a newline");
    text.lines()
        .map(|l| {
            let v: Value = serde_json::from_str(l)
                .unwrap_or_else(|e| panic!("not one JSON value ({e}): {l:?}"));
            assert!(v.is_object(), "not an object: {l}");
            v
        })
        .collect()
}

/// The staging files (`*.conf-join-*.tmp`) left in `dir`.
fn staging_left(dir: &Path) -> Vec<String> {
    std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|n| n.contains(".conf-join-") && n.ends_with(".tmp"))
        .collect()
}

fn md5_of(path: &Path) -> String {
    let out = Command::new("md5sum").arg(path).output().unwrap();
    String::from_utf8(out.stdout).unwrap()[..32].to_owned()
}

/// One uncovered line of the text output: its class, its line, and its decide word if any.
#[derive(Debug, PartialEq)]
struct TextMiss {
    kind: String,
    line: Value,
    decide: Option<String>,
}

fn text_misses(report: &str) -> Vec<TextMiss> {
    let mut out: Vec<TextMiss> = Vec::new();
    for l in report.lines() {
        if let Some(word) = l.strip_prefix("  decide: ") {
            let w = word.split(' ').next().unwrap().to_owned();
            out.last_mut().expect("a decide line under a miss").decide = Some(w);
            continue;
        }
        for kind in ["no-bucket", "no-slot", "not-found"] {
            if let Some(rest) = l.strip_prefix(kind).and_then(|r| r.strip_prefix(' ')) {
                out.push(TextMiss {
                    kind: kind.to_owned(),
                    line: serde_json::from_str(rest).unwrap(),
                    decide: None,
                });
            }
        }
    }
    out
}

fn text_count(report: &str, key: &str) -> u64 {
    let pre = format!("{key}: ");
    report
        .lines()
        .find_map(|l| l.strip_prefix(pre.as_str()))
        .unwrap_or_else(|| panic!("no `{key}` in {report}"))
        .parse()
        .unwrap()
}

/// `decide: uncovered=.. violations=.. false_alarms=.. unresolved=..` of the text.
fn text_decide_counts(report: &str) -> Value {
    let l = report
        .lines()
        .find(|l| l.starts_with("decide: uncovered="))
        .unwrap_or_else(|| panic!("no decide line in {report}"));
    let field = |k: &str| -> u64 {
        l.split(' ')
            .find_map(|f| f.strip_prefix(&format!("{k}=")))
            .unwrap()
            .parse()
            .unwrap()
    };
    serde_json::json!({
        "uncovered": field("uncovered"),
        "violations": field("violations"),
        "false_alarms": field("false_alarms"),
        "unresolved": field("unresolved"),
    })
}

fn file_head(enumeration: &str) -> Value {
    serde_json::json!({"tool": "traceforge", "program": "p", "size": "1", "model": "p2p",
                       "enumeration": enumeration})
}

/// Runs `conf-join FLAGS spec imp` with and without `--residual-out`, checks the text stdout and
/// exit code are the same, and checks the file against the text: the header, the records in order
/// and the closing line. Returns (exit code, records, closing line).
fn run_checked(flags: &[&str], spec: &Path, imp: &Path, out: &Path) -> (i32, Vec<Value>, Value) {
    let mut plain: Vec<&str> = flags.to_vec();
    plain.extend([p(spec), p(imp)]);
    let (o0, _, c0) = conf_join(&plain);
    let mut with: Vec<&str> = flags.to_vec();
    with.extend(["--residual-out", p(out), p(spec), p(imp)]);
    let (o1, _, c1) = conf_join(&with);
    assert_eq!(c1, c0, "exit code changed by --residual-out");
    let report = report_part(&o1);
    assert_eq!(report, report_part(&o0), "text changed by --residual-out");
    assert!(
        !o1.contains("conf-join-residual"),
        "the file's text on stdout"
    );

    assert!(
        staging_left(out.parent().unwrap()).is_empty(),
        "a staging file left beside {}",
        out.display()
    );
    let lines = read_residual(out);
    assert!(lines.len() >= 2, "no header or no closing line");
    let decide = flags.iter().any(|f| f.starts_with("--decide"));
    let merge = flags.contains(&"--merge");
    let imp_enum = if std::fs::read_to_string(imp)
        .unwrap()
        .contains("\"enumeration\":\"sampled\"")
    {
        "sampled"
    } else {
        "complete"
    };
    assert_eq!(
        lines[0],
        serde_json::json!({
            "format": "conf-join-residual",
            "version": 1,
            "spec": file_head("complete"),
            "impl": file_head(imp_enum),
            "mode": if merge { "merge" } else { "default" },
            "decide": decide,
        })
    );
    let records = lines[1..lines.len() - 1].to_vec();
    let close = lines[lines.len() - 1].clone();
    // The records: exactly the text's misses, in order, with their kinds and decide words.
    let from_file: Vec<TextMiss> = records
        .iter()
        .map(|r| {
            let keys: Vec<&String> = r.as_object().unwrap().keys().collect();
            assert_eq!(keys.len(), 3, "record keys: {r}");
            TextMiss {
                kind: r["kind"].as_str().unwrap().to_owned(),
                line: r["line"].clone(),
                decide: match &r["decide"] {
                    Value::Null => None,
                    Value::String(s) => Some(s.clone()),
                    other => panic!("decide is {other}"),
                },
            }
        })
        .collect();
    let from_text = text_misses(report);
    assert_eq!(from_file, from_text);
    if decide {
        assert!(
            from_file.iter().all(|m| m.decide.is_some()),
            "a record without decide under --decide"
        );
    } else {
        assert!(records.iter().all(|r| r["decide"].is_null()));
    }
    // The closing line: the text's verdict and counts.
    let verdict = report
        .lines()
        .find_map(|l| l.strip_prefix("verdict: "))
        .unwrap()
        .trim_end_matches(" (sampled)")
        .trim_end_matches(" (partial)");
    let counts = if decide {
        text_decide_counts(report)
    } else {
        serde_json::json!({"uncovered": text_count(report, "uncovered")})
    };
    assert_eq!(
        close,
        serde_json::json!({"verdict": verdict, "counts": counts})
    );
    assert_eq!(
        close["counts"]["uncovered"].as_u64().unwrap() as usize,
        records.len()
    );
    (c1, records, close)
}

fn modes() -> Vec<Vec<&'static str>> {
    vec![
        vec![],
        vec!["--merge"],
        vec!["--decide"],
        vec!["--merge", "--decide"],
    ]
}

#[test]
fn conforming_pair_has_no_records() {
    let f = files();
    for flags in modes() {
        let out = f.dir.join(format!("res-ok{}.jsonl", flags.join("")));
        let (c, records, close) = run_checked(&flags, &f.spec, &f.ok, &out);
        assert_eq!(c, 0);
        assert!(records.is_empty(), "{records:?}");
        assert_eq!(close["verdict"], "conforms");
        assert_eq!(close["counts"]["uncovered"], 0);
    }
}

#[test]
fn violation_has_one_record_per_class() {
    let f = files();
    for flags in modes() {
        let out = f.dir.join(format!("res-three{}.jsonl", flags.join("")));
        let (c, records, close) = run_checked(&flags, &f.spec, &f.three, &out);
        assert_eq!(c, 1);
        assert_eq!(close["verdict"], "violation");
        // By hand: one line of each class, each the implementation's line.
        let mut got: Vec<(String, Value)> = records
            .iter()
            .map(|r| (r["kind"].as_str().unwrap().to_owned(), r["line"].clone()))
            .collect();
        got.sort_by(|a, b| a.0.cmp(&b.0));
        let want: Vec<(String, Value)> = vec![
            ("no-bucket".into(), serve(7, &["Ok", "Ok", "Ok"])),
            ("no-slot".into(), serve(9, &["Ok"])),
            ("not-found".into(), m(1, [0, 1])),
        ]
        .into_iter()
        .map(|(k, l)| (k, serde_json::from_str(&l).unwrap()))
        .collect();
        assert_eq!(got, want, "flags {flags:?}");
        if flags.contains(&"--decide") {
            let n = |k: &str| close["counts"][k].as_u64().unwrap();
            assert_eq!(n("violations") + n("false_alarms") + n("unresolved"), 3);
        } else {
            assert_eq!(close["counts"], serde_json::json!({"uncovered": 3}));
        }
    }
}

#[test]
fn decide_budget_zero_records_match_the_text() {
    // `--decide-budget 0` (implies --decide): every record carries the text's decide word.
    let f = files();
    for merge in [false, true] {
        let mut flags = vec!["--decide-budget", "0"];
        if merge {
            flags.push("--merge");
        }
        let out = f.dir.join(format!("res-b0{merge}.jsonl"));
        let (c, records, _) = run_checked(&flags, &f.spec, &f.three, &out);
        assert_eq!(c, 1);
        assert_eq!(records.len(), 3);
    }
}

#[test]
fn sampled_implementation_has_no_verdict() {
    let f = files();
    for flags in modes() {
        let out = f.dir.join(format!("res-sampled{}.jsonl", flags.join("")));
        let (c, records, close) = run_checked(&flags, &f.spec, &f.sampled, &out);
        assert_eq!(c, 0);
        assert!(records.is_empty());
        assert_eq!(close["verdict"], "no verdict");
        assert_eq!(close["counts"]["uncovered"], 0);
    }
}

#[test]
fn an_existing_file_is_replaced() {
    let f = files();
    let out = f.dir.join("old.jsonl");
    std::fs::write(&out, "stale\nstale\nstale\nstale\nstale\nstale\nstale\n").unwrap();
    let (_, records, _) = run_checked(&[], &f.spec, &f.ok, &out);
    assert!(records.is_empty());
}

#[test]
fn refusals_exit_2_and_leave_no_file() {
    let f = files();
    let (s, ok) = (p(&f.spec), p(&f.ok));
    // An unwritable path (a directory): refused before the text report.
    let dir = f.dir.join("a-directory");
    std::fs::create_dir(&dir).unwrap();
    let (o, e, c) = conf_join(&["--residual-out", p(&dir), s, ok]);
    assert_eq!(c, 2);
    assert!(
        e.contains(&format!(
            "conf-join: refused: --residual-out {}: it is a directory",
            dir.display()
        )),
        "{e}"
    );
    assert!(
        !o.contains("verdict:"),
        "the text report after a refusal: {o}"
    );
    // Missing value.
    let (_, e, c) = conf_join(&[s, ok, "--residual-out"]);
    assert_eq!(c, 2);
    assert!(e.contains("--residual-out takes a value"), "{e}");
    // With --check-pairing.
    let out = f.dir.join("pairing.jsonl");
    let (_, e, c) = conf_join(&["--check-pairing", "--residual-out", p(&out), s, ok]);
    assert_eq!(c, 2);
    assert!(e.contains("--check-pairing takes only"), "{e}");
    assert!(!out.exists());
    // A refused join writes no file: a failed pairing check (a `bounded` specification) ...
    let bounded = write(&f.dir, "bounded.jsonl", "bounded", &[serve(1, &["Ok"])]);
    for flags in [vec![], vec!["--merge"]] {
        let out = f.dir.join(format!("refused-pairing{}.jsonl", flags.len()));
        let mut a = flags.clone();
        a.extend(["--residual-out", p(&out), p(&bounded), ok]);
        let (_, _, c) = conf_join(&a);
        assert_eq!(c, 2);
        assert!(!out.exists(), "a refused join wrote {}", out.display());
    }
    // ... and the join's own refusal (an unsorted file under --merge, the check skipped).
    let unsorted = f.dir.join("unsorted.jsonl");
    std::fs::write(
        &unsorted,
        format!(
            "{}\n{}\n{}\n",
            head("complete"),
            serve(2, &["Ok"]),
            serve(1, &["Ok"])
        ),
    )
    .unwrap();
    let out = f.dir.join("refused-join.jsonl");
    let (_, e, c) = conf_join(&[
        "--merge",
        "--no-pairing-check",
        "--residual-out",
        p(&out),
        s,
        p(&unsorted),
    ]);
    assert_eq!(c, 2);
    assert!(e.contains("conf-join: refused:"), "{e}");
    assert!(!out.exists(), "a refused join wrote {}", out.display());
}

#[test]
fn a_refused_cover_join_leaves_the_destination_as_it_was() {
    // The main join succeeds (a sampled implementation: no verdict), the --cover join is refused
    // (its indexed side must be `complete`): the run ends refused. An absent destination stays
    // absent, an older file keeps its content, and no staging file remains.
    let f = files();
    for older in [false, true] {
        let out = f.dir.join(format!("res-cover-{older}.jsonl"));
        if older {
            std::fs::write(&out, "older\n").unwrap();
        }
        let (o, e, c) = conf_join(&[
            "--cover",
            "x=B: has s Ok",
            "--residual-out",
            p(&out),
            p(&f.spec),
            p(&f.sampled),
        ]);
        assert_eq!(c, 2, "{o}");
        assert!(e.contains("conf-join: refused: --cover x: "), "{e}");
        if older {
            assert_eq!(std::fs::read_to_string(&out).unwrap(), "older\n");
        } else {
            assert!(!out.exists(), "a refused run left {}", out.display());
        }
        assert!(
            staging_left(&f.dir).is_empty(),
            "{:?}",
            staging_left(&f.dir)
        );
    }
    // Without --residual-out the same run is refused the same way.
    let (_, e, c) = conf_join(&["--cover", "x=B: has s Ok", p(&f.spec), p(&f.sampled)]);
    assert_eq!(c, 2);
    assert!(e.contains("conf-join: refused: --cover x: "), "{e}");
}

#[test]
fn a_write_error_refuses_the_run_and_leaves_no_staging_file() {
    // The destination's directory does not exist: the staging file cannot be created.
    let f = files();
    let out = f.dir.join("no-such-dir").join("res.jsonl");
    let (o, e, c) = conf_join(&["--residual-out", p(&out), p(&f.spec), p(&f.ok)]);
    assert_eq!(c, 2);
    assert!(
        e.contains(&format!(
            "conf-join: refused: --residual-out {}: ",
            out.display()
        )),
        "{e}"
    );
    assert!(
        !o.contains("verdict:"),
        "a text report after the refusal: {o}"
    );
    assert!(!out.exists());
    assert!(staging_left(&f.dir).is_empty());
}

#[test]
fn collisions_are_refused_before_the_join() {
    let f = files();
    let wdir = f.dir.join("w");
    std::fs::create_dir(&wdir).unwrap();
    let sym = f.dir.join("spec-link.jsonl");
    std::os::unix::fs::symlink(&f.spec, &sym).unwrap();
    let hard = f.dir.join("impl-hard.jsonl");
    std::fs::hard_link(&f.three, &hard).unwrap();
    let inside = wdir.join("res.jsonl");
    let cases: Vec<(&str, PathBuf, Vec<&str>, &str)> = vec![
        (
            "spec",
            f.spec.clone(),
            vec![],
            "it is the specification file",
        ),
        (
            "impl",
            f.three.clone(),
            vec![],
            "it is the implementation file",
        ),
        (
            "symlink to spec",
            sym.clone(),
            vec![],
            "it is the specification file",
        ),
        (
            "hard link to impl",
            hard.clone(),
            vec![],
            "it is the implementation file (a hard link)",
        ),
        (
            "inside --witness-dir",
            inside.clone(),
            vec!["--witness-dir", p(&wdir)],
            "it lies inside the --witness-dir directory",
        ),
    ];
    for (what, dest, extra, msg) in cases {
        let before = (md5_of(&f.spec), md5_of(&f.three));
        for merge in [false, true] {
            let mut a: Vec<&str> = extra.clone();
            if merge {
                a.push("--merge");
            }
            a.extend(["--residual-out", p(&dest), p(&f.spec), p(&f.three)]);
            let (o, e, c) = conf_join(&a);
            assert_eq!(c, 2, "{what}: {o}");
            assert!(
                e.contains(&format!(
                    "conf-join: refused: --residual-out {}: {msg}",
                    dest.display()
                )),
                "{what}: {e}"
            );
            assert!(!o.contains("verdict:"), "{what}: a text report: {o}");
        }
        assert_eq!(
            (md5_of(&f.spec), md5_of(&f.three)),
            before,
            "{what}: an input changed"
        );
        assert!(staging_left(&f.dir).is_empty(), "{what}");
    }
    assert!(!inside.exists());
    assert!(
        std::fs::read_dir(&wdir).unwrap().next().is_none(),
        "the witness directory was written"
    );
}

#[test]
fn inside_a_witness_dir_not_yet_created_is_refused() {
    // The witness directory does not exist yet (the join creates it); the residual path names a
    // file inside it, the two written absolute or relative to the working directory in each
    // combination. Each is the same file inside the directory, refused before the join.
    let f = files();
    let mut failures = Vec::new();
    for (i, (wit_relative, res_relative)) in
        [(false, true), (true, false), (true, true), (false, false)]
            .into_iter()
            .enumerate()
    {
        let name = format!("w-new-{i}");
        let wdir = f.dir.join(&name);
        let wit = if wit_relative {
            name.clone()
        } else {
            p(&wdir).to_owned()
        };
        let res = if res_relative {
            format!("{name}/res.jsonl")
        } else {
            p(&wdir.join("res.jsonl")).to_owned()
        };
        let out = {
            let _r = spawn_guard();
            Command::new(env!("CARGO_BIN_EXE_conf-join"))
                .current_dir(&f.dir)
                .args([
                    "--witness-dir",
                    &wit,
                    "--residual-out",
                    &res,
                    p(&f.spec),
                    p(&f.three),
                ])
                .output()
                .unwrap()
        };
        let e = String::from_utf8(out.stderr).unwrap();
        println!(
            "witness {wit} residual {res}: exit {:?}\n{e}",
            out.status.code()
        );
        if out.status.code() != Some(2)
            || !e.contains("it lies inside the --witness-dir directory")
            || wdir.join("res.jsonl").exists()
        {
            failures.push(format!(
                "witness `{wit}`, residual `{res}`: exit {:?}, residual inside the directory: {}",
                out.status.code(),
                wdir.join("res.jsonl").exists()
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "not refused:\n  {}",
        failures.join("\n  ")
    );
}

#[test]
fn false_alarm_and_unresolved_records() {
    // decide_cli.rs's fixtures: rows A `s "A"`, `r "ok"`; B `s "B"`, `r "ok"`. The
    // specification {[0,0,0,1], [0,1,0,0]} against the implementation {[0,0,0,0]}: one not-found
    // line, a false alarm under --decide, unresolved under --decide-budget 0.
    let f = files();
    let row = |c: [u8; 4]| {
        format!(
            "{{\"statuses\":{{\"A\":\"done\",\"B\":\"done\"}},\"words\":{{\"A\":[{{\"s\":\"A\"}},{{\"r\":\"ok\"}}],\"B\":[{{\"s\":\"B\"}},{{\"r\":\"ok\"}}]}},\"counts\":[{},{},{},{}]}}",
            c[0], c[1], c[2], c[3]
        )
    };
    let spec = write(
        &f.dir,
        "fa-spec.jsonl",
        "complete",
        &[row([0, 0, 0, 1]), row([0, 1, 0, 0])],
    );
    let imp = write(&f.dir, "fa-impl.jsonl", "complete", &[row([0, 0, 0, 0])]);
    for merge in [false, true] {
        for (flags, word, key) in [
            (vec!["--decide"], "false-alarm", "false_alarms"),
            (vec!["--decide-budget", "0"], "unresolved", "unresolved"),
        ] {
            let mut a = flags.clone();
            if merge {
                a.push("--merge");
            }
            let out = f.dir.join(format!("res-{word}-{merge}.jsonl"));
            let (c, records, close) = run_checked(&a, &spec, &imp, &out);
            assert_eq!(c, 1, "{word}");
            assert_eq!(records.len(), 1);
            assert_eq!(records[0]["kind"], "not-found");
            assert_eq!(records[0]["decide"], word);
            assert_eq!(close["counts"][key], 1, "{close}");
            assert_eq!(close["counts"]["violations"], 0, "{close}");
        }
    }
}

#[test]
fn published_with_witness_dir_and_cover() {
    // A successful run with --witness-dir and --cover: the file is published, and stdout (with its
    // graph and cover lines) and the witness directory are those of the same run without it.
    let f = files();
    let run = |tag: &str, residual: Option<&Path>| {
        let w = f.dir.join(format!("wit-{tag}"));
        let mut a = vec!["--cover", "ok=B: has s Ok", "--witness-dir", p(&w)];
        if let Some(r) = residual {
            a.extend(["--residual-out", p(r)]);
        }
        a.extend([p(&f.spec), p(&f.three)]);
        let (o, _, c) = conf_join(&a);
        let mut files: Vec<(String, String)> = std::fs::read_dir(&w)
            .unwrap()
            .map(|e| {
                let e = e.unwrap();
                let text = std::fs::read_to_string(e.path()).unwrap();
                (
                    e.file_name().to_string_lossy().into_owned(),
                    text.replace(p(&w), "<W>"),
                )
            })
            .collect();
        files.sort();
        (report_part(&o).replace(p(&w), "<W>"), c, files)
    };
    let out = f.dir.join("res-wit.jsonl");
    let (o0, c0, w0) = run("a", None);
    let (o1, c1, w1) = run("b", Some(&out));
    assert_eq!(c1, c0);
    assert_eq!(c1, 1);
    assert_eq!(o1, o0, "stdout changed by --residual-out");
    assert!(o1.contains("  graph: "), "no graph lines: {o1}");
    assert!(o1.contains("cover ok: "), "no cover line: {o1}");
    assert_eq!(w1, w0, "the witness directory changed by --residual-out");
    assert!(!w1.is_empty());
    assert!(staging_left(&f.dir).is_empty());
    let lines = read_residual(&out);
    assert_eq!(lines.len(), 2 + 3, "header, three records, close");
    assert_eq!(lines[4]["verdict"], "violation");
}

#[test]
fn header_strings_needing_escapes_round_trip() {
    // program `p"q\r` and size `1\"2` in both headers (JSON-escaped in the files).
    let f = files();
    let h = head("complete")
        .replace("\"program\":\"p\"", r#""program":"p\"q\\r""#)
        .replace("\"size\":\"1\"", r#""size":"1\\\"2""#);
    assert!(h.contains(r#""program":"p\"q\\r""#), "{h}");
    let mk = |name: &str, lines: &[String]| {
        let path = f.dir.join(name);
        let mut ls = lines.to_vec();
        ls.sort();
        std::fs::write(&path, format!("{h}\n{}\n", ls.join("\n"))).unwrap();
        path
    };
    let spec = mk("esc-spec.jsonl", &[serve(1, &["Ok"]), serve(2, &["Ok"])]);
    let imp = mk("esc-impl.jsonl", &[serve(1, &["Ok"]), serve(9, &["Ok"])]);
    let out = f.dir.join("res-esc.jsonl");
    let (o, e, c) = conf_join(&["--residual-out", p(&out), p(&spec), p(&imp)]);
    assert_eq!(c, 1, "{o}{e}");
    let lines = read_residual(&out);
    for side in ["spec", "impl"] {
        assert_eq!(lines[0][side]["program"], "p\"q\\r", "{}", lines[0]);
        assert_eq!(lines[0][side]["size"], "1\\\"2", "{}", lines[0]);
    }
    assert_eq!(lines.len(), 3);
}

// ------------------------------------------------ staging and path resolution --

/// `conf-join ARGS` run in `cwd`: (stdout, stderr, exit code).
fn conf_join_in(cwd: &Path, args: &[&str]) -> (String, String, i32) {
    let out = {
        let _r = spawn_guard();
        Command::new(env!("CARGO_BIN_EXE_conf-join"))
            .current_dir(cwd)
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
        "conf-join (in {}) {args:?}: exit {}\n--- stdout\n{}--- stderr\n{}---",
        cwd.display(),
        r.2,
        r.0,
        r.1
    );
    r
}

fn entries(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    v.sort();
    v
}

#[test]
fn dot_dot_in_witness_and_residual_paths() {
    // `absolute` resolves `..` after a missing component by popping it, so
    // - `--witness-dir w/../w --residual-out w/index.tsv` names a file inside `w`: refused before
    //   the join, nothing written, `w` left as it was;
    // - `--witness-dir w --residual-out w/../out.jsonl` names `out.jsonl` beside `w`: accepted,
    //   the file published there (the join creates `w` before the residual is staged).
    // Each with `w` absent and existing (empty), the paths relative to the working directory and
    // absolute.
    let f = files();
    let (s, i) = (p(&f.spec), p(&f.three));
    let mut n = 0;
    for exists in [false, true] {
        for absolute in [false, true] {
            n += 1;
            let base = f.dir.join(format!("dd-{n}"));
            std::fs::create_dir(&base).unwrap();
            let w = base.join("w");
            let mk = |rel: &str| {
                if absolute {
                    format!("{}/{rel}", base.display())
                } else {
                    rel.to_owned()
                }
            };
            let what = format!("w exists {exists}, absolute {absolute}");
            // Refused.
            if exists {
                std::fs::create_dir(&w).unwrap();
            }
            let (wit, res) = (mk("w/../w"), mk("w/index.tsv"));
            let (o, e, c) = conf_join_in(
                &base,
                &["--witness-dir", &wit, "--residual-out", &res, s, i],
            );
            assert_eq!(c, 2, "{what}: not refused: {e}");
            assert!(
                e.contains(&format!("conf-join: refused: --residual-out {res}: it lies inside the --witness-dir directory")),
                "{what}: {e}"
            );
            assert!(!o.contains("verdict:"), "{what}: the join ran: {o}");
            if exists {
                assert!(
                    entries(&w).is_empty(),
                    "{what}: w written: {:?}",
                    entries(&w)
                );
            } else {
                assert!(!w.exists(), "{what}: w created");
            }
            assert_eq!(
                entries(&base),
                if exists { vec!["w".to_owned()] } else { vec![] },
                "{what}"
            );
            // Accepted.
            let (wit, res) = (mk("w"), mk("w/../out.jsonl"));
            let (_, e, c) = conf_join_in(
                &base,
                &["--witness-dir", &wit, "--residual-out", &res, s, i],
            );
            assert_eq!(c, 1, "{what}: {e}");
            assert_eq!(
                entries(&base),
                vec!["out.jsonl".to_owned(), "w".to_owned()],
                "{what}"
            );
            assert!(
                !entries(&w).iter().any(|x| x.contains("out.jsonl")),
                "{what}: {:?}",
                entries(&w)
            );
            assert!(
                entries(&w).contains(&"index.tsv".to_owned()),
                "{what}: {:?}",
                entries(&w)
            );
            let lines = read_residual(&base.join("out.jsonl"));
            assert_eq!(lines[0]["format"], "conf-join-residual");
            assert_eq!(lines.len(), 5, "{what}: header, three records, close");
            assert!(
                staging_left(&base).is_empty() && staging_left(&w).is_empty(),
                "{what}"
            );
        }
    }
}

#[test]
fn staging_file_not_creatable_refuses_and_keeps_the_destination() {
    // The destination's directory is read-only (the tests do not run as root): the exclusive
    // creation of the staging file fails, the run is refused before the text report, the older
    // destination keeps its content, and the inputs are unchanged.
    use std::os::unix::fs::PermissionsExt as _;
    let f = files();
    let ro = f.dir.join("read-only");
    std::fs::create_dir(&ro).unwrap();
    let out = ro.join("res.jsonl");
    std::fs::write(&out, "older\n").unwrap();
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).unwrap();
    let before = (md5_of(&f.spec), md5_of(&f.three));
    let (o, e, c) = conf_join(&["--residual-out", p(&out), p(&f.spec), p(&f.three)]);
    let listing = entries(&ro);
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(c, 2, "{e}");
    assert!(
        e.contains(&format!(
            "conf-join: refused: --residual-out {}: creating the staging file {}.conf-join-",
            out.display(),
            out.display()
        )),
        "{e}"
    );
    assert!(
        !o.contains("verdict:"),
        "a text report before the refusal: {o}"
    );
    assert_eq!(std::fs::read_to_string(&out).unwrap(), "older\n");
    assert_eq!(listing, vec!["res.jsonl".to_owned()]);
    assert_eq!((md5_of(&f.spec), md5_of(&f.three)), before);
}

#[test]
fn rename_failure_refuses_and_removes_the_staging_file() {
    // `DIR/out.jsonl/` (a trailing slash): no collision, the staging file is created beside it as
    // `DIR/out.jsonl.conf-join-<pid>.tmp` (`with_file_name` ignores the slash), and the rename onto
    // a path ending in `/` fails (ENOTDIR for a regular file). The run is refused after the text
    // report, the staging file removed (so no "removing the staging file" note), nothing published.
    let f = files();
    let base = f.dir.join("rename");
    std::fs::create_dir(&base).unwrap();
    let dest = format!("{}/out.jsonl/", base.display());
    let (o, e, c) = conf_join(&["--residual-out", &dest, p(&f.spec), p(&f.three)]);
    assert_eq!(c, 2, "{e}");
    assert!(
        e.contains(&format!("conf-join: refused: --residual-out {dest}: ")),
        "{e}"
    );
    assert!(e.contains("Not a directory"), "{e}");
    assert!(!e.contains("removing the staging file"), "{e}");
    assert!(
        o.contains("verdict: violation"),
        "the report precedes the rename: {o}"
    );
    assert!(entries(&base).is_empty(), "{:?}", entries(&base));
}

// ------------------------------------------------ dangling links, panics --

#[test]
fn dangling_links_into_an_absent_witness_dir_are_refused() {
    // `resolve_path` replaces a dangling link by its target, resolved relative to the link's
    // directory (chains followed), so each destination below names a file inside `w` (absent):
    // refused before the join, `w` not created, nothing written, the links left as they were.
    use std::os::unix::fs::symlink;
    let f = files();
    let (s, i) = (p(&f.spec), p(&f.three));
    type Case = (&'static str, Box<dyn Fn(&Path)>, &'static str);
    let cases: Vec<Case> = vec![
        (
            "alias -> w (relative)",
            Box::new(|b: &Path| symlink("w", b.join("alias")).unwrap()),
            "alias/index.tsv",
        ),
        (
            "alias -> w (absolute)",
            Box::new(|b: &Path| symlink(b.join("w"), b.join("alias")).unwrap()),
            "alias/index.tsv",
        ),
        (
            "a -> b -> w",
            Box::new(|b: &Path| {
                symlink("b", b.join("a")).unwrap();
                symlink("w", b.join("b")).unwrap();
            }),
            "a/index.tsv",
        ),
        (
            "a -> b (absolute) -> w",
            Box::new(|b: &Path| {
                symlink(b.join("b"), b.join("a")).unwrap();
                symlink("w", b.join("b")).unwrap();
            }),
            "a/res.jsonl",
        ),
        (
            "res -> w/index.tsv (the destination a link)",
            Box::new(|b: &Path| symlink("w/index.tsv", b.join("res")).unwrap()),
            "res",
        ),
    ];
    for (n, (what, setup, res)) in cases.into_iter().enumerate() {
        let base = f.dir.join(format!("dl-{n}"));
        std::fs::create_dir(&base).unwrap();
        setup(&base);
        let before = entries(&base);
        let (o, e, c) = conf_join_in(&base, &["--witness-dir", "w", "--residual-out", res, s, i]);
        assert_eq!(c, 2, "{what}: not refused: {e}");
        assert!(
            e.contains(&format!("conf-join: refused: --residual-out {res}: it lies inside the --witness-dir directory")),
            "{what}: {e}"
        );
        assert!(!o.contains("verdict:"), "{what}: the join ran");
        assert!(!base.join("w").exists(), "{what}: w created");
        assert_eq!(entries(&base), before, "{what}: something written");
    }
}

#[test]
fn links_outside_the_witness_dir_are_accepted() {
    use std::os::unix::fs::symlink;
    let f = files();
    let (s, i) = (p(&f.spec), p(&f.three));
    // The destination a dangling link to `elsewhere/x.jsonl` (absent): it resolves outside `w`,
    // so the run is accepted. The staging file is created beside the link (the name given), and
    // the rename replaces the link itself by the file: `out.jsonl` becomes a regular file, the
    // link's target is never created.
    let base = f.dir.join("lo-1");
    std::fs::create_dir(&base).unwrap();
    symlink("elsewhere/x.jsonl", base.join("out.jsonl")).unwrap();
    let (_, e, c) = conf_join_in(
        &base,
        &["--witness-dir", "w", "--residual-out", "out.jsonl", s, i],
    );
    assert_eq!(c, 1, "{e}");
    let meta = std::fs::symlink_metadata(base.join("out.jsonl")).unwrap();
    assert!(
        meta.file_type().is_file(),
        "out.jsonl is not a regular file: {meta:?}"
    );
    assert!(!base.join("elsewhere").exists());
    assert_eq!(read_residual(&base.join("out.jsonl")).len(), 5);
    assert_eq!(entries(&base), vec!["out.jsonl".to_owned(), "w".to_owned()]);
    // A directory component linking to an existing directory outside `w`: published there.
    let base = f.dir.join("lo-2");
    std::fs::create_dir_all(base.join("elsewhere")).unwrap();
    symlink("elsewhere", base.join("out")).unwrap();
    let (_, e, c) = conf_join_in(
        &base,
        &["--witness-dir", "w", "--residual-out", "out/x.jsonl", s, i],
    );
    assert_eq!(c, 1, "{e}");
    assert_eq!(entries(&base.join("elsewhere")), vec!["x.jsonl".to_owned()]);
    assert_eq!(read_residual(&base.join("elsewhere/x.jsonl")).len(), 5);
    assert!(!base.join("w").join("x.jsonl").exists());
}

#[test]
fn a_panic_on_stdout_leaves_no_staging_file_and_no_destination() {
    // stdout is /dev/full: the residual is staged, then the text report's `print!` fails and
    // panics (exit 101). The `Staging` guard removes the staging file while unwinding; nothing is
    // published, and an older destination keeps its content.
    let f = files();
    for older in [false, true] {
        let base = f.dir.join(format!("full-{older}"));
        std::fs::create_dir(&base).unwrap();
        let out = base.join("res.jsonl");
        if older {
            std::fs::write(&out, "older\n").unwrap();
        }
        let full = std::fs::File::options()
            .write(true)
            .open("/dev/full")
            .unwrap();
        let r = {
            let _g = spawn_guard();
            Command::new(env!("CARGO_BIN_EXE_conf-join"))
                .args(["--residual-out", p(&out), p(&f.spec), p(&f.three)])
                .stdout(std::process::Stdio::from(full))
                .output()
                .unwrap()
        };
        let e = String::from_utf8(r.stderr).unwrap();
        println!("older {older}: exit {:?}\n{e}", r.status.code());
        assert_eq!(r.status.code(), Some(101), "{e}");
        assert!(e.contains("panicked"), "{e}");
        if older {
            assert_eq!(std::fs::read_to_string(&out).unwrap(), "older\n");
            assert_eq!(entries(&base), vec!["res.jsonl".to_owned()]);
        } else {
            assert!(entries(&base).is_empty(), "{:?}", entries(&base));
        }
    }
}
