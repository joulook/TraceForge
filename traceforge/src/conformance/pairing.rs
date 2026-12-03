//! The pairing check: before two summary files are compared, verify the
//! restrictions a meaningful join needs, each reported with its row (`C2` …
//! `C19`) of the release-1 comparison contract between JMC's and TraceForge's
//! summary files.
//!
//! The rows checked here, on the files alone:
//! - **C2**: `visible` and, when both headers carry it, `roles` are byte-sorted
//!   lists of distinct names, and equal on both sides.
//! - **C3**: the two `model`s are equal and in the supported set `p2p`, `asyn`.
//! - **C4**: the specification's `enumeration` is `complete`.
//! - **C6**: each file's lines are distinct (by their normal form), a repeat
//!   naming the first line it repeats; under `--merge` they are also in byte
//!   order.
//! - **C10**: every count is at most 2^31−1 (the bound both readers accept) and
//!   every word has at most 2^31−1 events. Under `--decide` a count above 65535
//!   is a warning: Decide refuses it only in a line it classifies. C10 covers
//!   every line: a count above the bound is reported even in a line the reader
//!   would also refuse (a count longer than its word). A line the reader accepts
//!   is checked on the values it parsed (`ONE-PARSE`: the check parses each line
//!   once, with the join's parser); a refused line, on its raw JSON.
//! - **C13**: a tag used on both sides is used with the same field arities on
//!   both. A tag seen on one side only is a warning, never a failure: a
//!   specification-only tag is one the implementation never sends, and an
//!   implementation-only tag is left to the join, which reports its lines as
//!   uncovered. When the two sets differ and either side uses the tag both
//!   with and without fields, the failure names that side (C13u's suffix).
//! - **C13u**: SPEC.md §4's encoded-name rule, on each file: a tag written
//!   with arity 0 and with a positive arity in one file is a warning (one
//!   encoded name for a unit value and a value with fields). A warning, not a
//!   failure: existing exports have such tags and pass C13. Emitted after both
//!   files are read and before the two-sided rows, specification first.
//! - **C18**: identities are role names. A role name is a JSON string and
//!   cannot be told from any other string, and a tag name does not establish a
//!   type, so C18 cannot fail on the files alone: it is the programs'
//!   obligation. A value tagged `ThreadId` or `Tid` (the names of the two tools'
//!   identity types) is a warning that it may be a raw identity.
//! - **C19** (P5 amendment 1): no specification line has status `err`, since a
//!   specification raises no assertion. A failure; the specification-side readers
//!   (both joins, `online --spec`) also refuse such a line without the check.
//!
//! `online --spec` runs the same check with the program in the
//! implementation file's place ([`check_pairing_program`]): its visible names,
//! its roles and its model stand for the implementation header's; C3 checks
//! only that the models are equal, and C13 and C13u are not checked.
//!
//! A header the join's reader refuses (a missing or ill-typed field, an invalid,
//! unsorted or repeated role name, `roles` omitting a visible name, a form no
//! writer emits) stops the check: it returns the reader's refusal, with the
//! same text, and checks nothing else, so it is printed once and no warning
//! precedes it. A line that does not parse as a summary is not a pairing
//! failure: the check skips its tags (C13, C13u, C18), and the join refuses it with
//! its own message. Such a line still counts for C6, by its text, and for C10.
//! A file that cannot be read, or a header or line that is not a JSON object,
//! is refused here as in the join.

use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use std::path::Path;

use serde_json::Value;

use crate::conformance::compact::OrdCounts;
use crate::conformance::interchange::{parse_line_scan, sorted_names, JoinError, PreRead, ReadFile, SeenKeys};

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
    let (s, sf) = read_side(spec, opts, &mut report, keep, true)?;
    let (i, imf) = read_side(imp, opts, &mut report, keep, false)?;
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
    let (s, _) = read_side(spec, opts, &mut report, false, true)?;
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
    spec: bool,
) -> Result<(Side, Option<ReadFile>), JoinError> {
    let at = |line: Option<usize>, what: String| {
        JoinError(match line {
            Some(n) => format!("{}: line {n}: {what}", path.display()),
            None => format!("{}: {what}", path.display()),
        })
    };
    // `N2`: a gzip file is read decompressed (detected by its first bytes).
    let mut lines = super::summary_io::open(path)
        .map_err(|e| at(None, e.to_string()))?
        .lines();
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
    // `ONE-PARSE`: per line, the tags first recorded by it (undone if the line
    // is refused), its C18 messages, its words' lengths.
    let mut undo: Vec<(String, usize)> = Vec::new();
    let mut c18: Vec<String> = Vec::new();
    let mut lens: Vec<usize> = Vec::new();
    for (k, l) in lines.enumerate() {
        let number = k + 2;
        let l = l.map_err(|e| at(Some(number), e.to_string()))?;
        // `ONE-PARSE`: the join's parse, which reports the line's tags as it
        // goes; C10, C13 and C18 are read off it. C13 and C18 only from a line
        // the reader accepts.
        undo.clear();
        c18.clear();
        let parsed = {
            let tags = &mut out.tags;
            let mut on_tag = |t: &str, arity: usize| {
                if t == "ThreadId" || t == "Tid" {
                    c18.push(identity_tag(t));
                }
                match tags.get_mut(t) {
                    Some(set) => {
                        if set.insert(arity) {
                            undo.push((t.to_owned(), arity));
                        }
                    }
                    None => {
                        tags.insert(t.to_owned(), BTreeSet::from([arity]));
                        undo.push((t.to_owned(), arity));
                    }
                }
            };
            parse_line_scan(&l, &sorted, &mut on_tag, Some(&mut lens))
        };
        // C19 (P5 amendment 1): no specification line has status `err`.
        if spec {
            if let Ok((_, summary, _)) = &parsed {
                if sorted.iter().any(|n| {
                    summary.sig.status(n) == Some(crate::conformance::morphism::Status::Errored)
                }) {
                    fail(
                        report,
                        "C19",
                        crate::conformance::interchange::c19_text(number),
                    );
                }
            }
        }
        match &parsed {
            Ok((_, summary, _)) => {
                // C10, on the counts and words the reader accepted (the same
                // values, in the same order, as the line's `counts` and `words`).
                match &summary.ord {
                    OrdCounts::U8(v) => c10_counts(v.iter().map(|&c| u64::from(c)), opts, number, report, &fail, &warn),
                    OrdCounts::U16(v) => c10_counts(v.iter().map(|&c| u64::from(c)), opts, number, report, &fail, &warn),
                    OrdCounts::U32(v) => c10_counts(v.iter().map(|&c| u64::from(c)), opts, number, report, &fail, &warn),
                }
                for (n, &len) in sorted.iter().zip(&lens) {
                    if len as u64 > WORD_MAX {
                        fail(
                            report,
                            "C10",
                            format!("line {number}: the word of `{n}` has {len} events (at most 2^31-1)"),
                        );
                    }
                }
                for what in c18.drain(..) {
                    warn(report, "C18", format!("line {number}: {what}"));
                }
            }
            Err(_) => {
                // A refused line records no tags; the old reading gives its
                // refusal (not JSON, not an object) and its C10.
                for (t, arity) in undo.drain(..) {
                    if let Some(set) = out.tags.get_mut(&t) {
                        set.remove(&arity);
                        if set.is_empty() {
                            out.tags.remove(&t);
                        }
                    }
                }
                let v: Value =
                    serde_json::from_str(&l).map_err(|e| at(Some(number), format!("not JSON: {e}")))?;
                let Value::Object(m) = &v else {
                    return Err(at(Some(number), "the line is not a JSON object".into()));
                };
                // C19 on the line's text when the reader refuses it.
                if spec {
                    if let Some(Value::Object(sm)) = m.get("statuses") {
                        if sm.values().any(|v| v.as_str() == Some("err")) {
                            fail(
                                report,
                                "C19",
                                crate::conformance::interchange::c19_text(number),
                            );
                        }
                    }
                }
                if let Some(Value::Array(cs)) = m.get("counts") {
                    c10_counts(cs.iter().filter_map(Value::as_u64), opts, number, report, &fail, &warn);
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

/// C18's text for a value tagged `t`, an identity type's name.
fn identity_tag(t: &str) -> String {
    format!(
        "a value is tagged {}, the name of an identity type; if it is a process \
         identity, the programs must send its role name instead",
        crate::conformance::interchange::json_string(t)
    )
}

/// C10 on a line's counts, in order: the first above [`COUNT_MAX`] fails;
/// else, under `--decide`, the first above [`DECIDE_COUNT_MAX`] warns.
fn c10_counts(
    mut counts: impl Iterator<Item = u64> + Clone,
    opts: PairingOpts,
    number: usize,
    report: &mut PairingReport,
    fail: &dyn Fn(&mut PairingReport, &'static str, String),
    warn: &dyn Fn(&mut PairingReport, &'static str, String),
) {
    if let Some(c) = counts.clone().find(|&c| c > COUNT_MAX) {
        fail(
            report,
            "C10",
            format!("line {number}: the count {c} is out of bounds (both readers accept counts up to 2^31-1)"),
        );
    } else if let Some(c) = counts.find(|&c| opts.decide && c > DECIDE_COUNT_MAX) {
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
