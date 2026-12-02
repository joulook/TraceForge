//! The slice language of `slice.rs`, tested from its header
//! doc (the language and its semantics), not from the code's output. Parsing is checked against
//! the parsed structure written by hand; matching on hand-written exported lines whose verdict
//! is derived from the doc (first occurrence of the left pattern; `step` = the sends after it up
//! to the next receive; a missing role fails the clause).

use super::*;

fn parse(t: &str) -> Slice {
    Slice::parse(t).unwrap_or_else(|e| panic!("conformance: slice test: `{t}` refused: {e}"))
}

fn err(t: &str) -> String {
    match Slice::parse(t) {
        Ok(s) => panic!("conformance: slice test: `{t}` accepted: {s:?}"),
        Err(e) => e,
    }
}

fn s(tag: &str, fields: Option<Vec<Field>>) -> Pat {
    Pat {
        send: true,
        tag: tag.into(),
        fields,
    }
}

fn r(tag: &str, fields: Option<Vec<Field>>) -> Pat {
    Pat {
        send: false,
        tag: tag.into(),
        fields,
    }
}

fn v(name: &str, fs: Option<Vec<Field>>) -> Field {
    Field::Variant(name.into(), fs)
}

/// An exported line with the given roles' words (each a JSON array text); statuses `done`.
fn line(words: &[(&str, &str)]) -> String {
    let st: Vec<String> = words
        .iter()
        .map(|(n, _)| format!("\"{n}\":\"done\""))
        .collect();
    let ws: Vec<String> = words.iter().map(|(n, w)| format!("\"{n}\":{w}")).collect();
    format!(
        "{{\"statuses\":{{{}}},\"words\":{{{}}},\"counts\":[]}}",
        st.join(","),
        ws.join(",")
    )
}

fn holds(pred: &str, words: &[(&str, &str)]) -> bool {
    let l = line(words);
    parse(pred)
        .matches_line(&l)
        .unwrap_or_else(|e| panic!("conformance: slice test: {l}: {e}"))
}

fn yes(pred: &str, words: &[(&str, &str)]) {
    assert!(
        holds(pred, words),
        "conformance: slice test: `{pred}` fails on {}",
        line(words)
    );
}

fn no(pred: &str, words: &[(&str, &str)]) {
    assert!(
        !holds(pred, words),
        "conformance: slice test: `{pred}` holds on {}",
        line(words)
    );
}

// ------------------------------------------------------------------ parsing --

#[test]
fn parse_every_body_form() {
    let sl = parse(
        "X1=A: has s T && A: no r U && B: s P then r Q && B: r P then no s Q && c-d.e: r M step s N",
    );
    assert_eq!(sl.name, "X1");
    assert_eq!(
        sl.clauses,
        vec![
            ("A".to_owned(), Body::Has(s("T", None))),
            ("A".to_owned(), Body::No(r("U", None))),
            ("B".to_owned(), Body::Then(s("P", None), r("Q", None))),
            ("B".to_owned(), Body::ThenNo(r("P", None), s("Q", None))),
            ("c-d.e".to_owned(), Body::Step(r("M", None), s("N", None))),
        ]
    );
}

#[test]
fn parse_fields_all_kinds() {
    let sl = parse(r#"n_a-1 = A: has s Status(_, -12, 7, "x", true, false, null, Working)"#);
    assert_eq!(sl.name, "n_a-1");
    assert_eq!(
        sl.clauses,
        vec![(
            "A".to_owned(),
            Body::Has(s(
                "Status",
                Some(vec![
                    Field::Any,
                    Field::Int(-12),
                    Field::Int(7),
                    Field::Str("x".into()),
                    Field::Bool(true),
                    Field::Bool(false),
                    Field::Null,
                    v("Working", None),
                ])
            ))
        )]
    );
}

#[test]
fn parse_nested_variants_and_empty_lists() {
    let sl = parse(r#"N=A: has r T(W(1, V(_, "y")), U(), Z) && A: has s E()"#);
    assert_eq!(
        sl.clauses,
        vec![
            (
                "A".to_owned(),
                Body::Has(r(
                    "T",
                    Some(vec![
                        v(
                            "W",
                            Some(vec![
                                Field::Int(1),
                                v("V", Some(vec![Field::Any, Field::Str("y".into())])),
                            ])
                        ),
                        v("U", Some(vec![])),
                        v("Z", None),
                    ])
                ))
            ),
            ("A".to_owned(), Body::Has(s("E", Some(vec![])))),
        ]
    );
}

#[test]
fn parse_string_escapes_and_specials() {
    // `\"` and `\\` inside a string; `=`, `&&`, `:` and `)` inside a string are text.
    let sl = parse(r#"E=A: has s T("a\"b", "c\\d", "x=y && z: )")"#);
    assert_eq!(
        sl.clauses,
        vec![(
            "A".to_owned(),
            Body::Has(s(
                "T",
                Some(vec![
                    Field::Str("a\"b".into()),
                    Field::Str("c\\d".into()),
                    Field::Str("x=y && z: )".into()),
                ])
            ))
        )]
    );
}

#[test]
fn parse_name_is_trimmed_and_whitespace_free_form() {
    let sl = parse("  R2 =server:r Completed(\"t1\")step s StreamClose(1)");
    assert_eq!(sl.name, "R2");
    assert_eq!(
        sl.clauses,
        vec![(
            "server".to_owned(),
            Body::Step(
                r("Completed", Some(vec![Field::Str("t1".into())])),
                s("StreamClose", Some(vec![Field::Int(1)]))
            )
        )]
    );
}

#[test]
fn parse_the_doc_example() {
    let sl = parse(
        "R2=server: no s Status(_,_,Working,false) && server: no s Status(_,_,AuthRequired,false) \
         && server: r Completed(\"t1\") step s StreamClose(1)",
    );
    assert_eq!(sl.clauses.len(), 3);
    assert_eq!(
        sl.clauses[1],
        (
            "server".to_owned(),
            Body::No(s(
                "Status",
                Some(vec![
                    Field::Any,
                    Field::Any,
                    v("AuthRequired", None),
                    Field::Bool(false)
                ])
            ))
        )
    );
}

#[test]
fn parse_errors() {
    let cases: &[(&str, &str)] = &[
        // no `NAME=`
        ("A: has s T", "no `NAME=`"),
        // bad names
        ("=A: has s T", "the name must be"),
        ("a b=A: has s T", "the name must be"),
        ("x!=A: has s T", "the name must be"),
        // missing `:`
        ("X=A has s T", "expected `:` after the role `A`"),
        // unknown direction
        ("X=A: has x T", "expected `s` or `r`, found `x`"),
        ("X=A: q T then s U", "expected `s` or `r`, found `q`"),
        // unterminated strings
        ("X=A: has s T(\"abc", "an unterminated string"),
        ("X=A: has s T(\"abc\\", "an unterminated string"),
        // trailing tokens
        ("X=A: has s T )", "unexpected `)`"),
        ("X=A: no s T then s U", "unexpected `then`"),
        ("X=A: has s T B: has s U", "unexpected `B`"),
        // no `then`/`step` after a bare pattern
        ("X=A: s T", "expected `then` or `step`"),
        ("X=A: s T or s U", "expected `then` or `step`"),
        // empty predicate, missing pieces
        ("X=", "expected a role at the end"),
        ("X=A:", "expected `s` or `r` at the end"),
        ("X=A: has s", "expected a tag at the end"),
        ("X=A: has s T && ", "expected a role at the end"),
        ("X=A: has s T(1 2)", "expected `,` or `)` in a field list"),
        ("X=A: has s T(1,", "expected a field at the end"),
        ("X=A: has s T(,)", "expected a field, found `,`"),
        ("X=A: has s T(1", "expected `,` or `)`"),
        // bad characters / integers
        ("X=A: has s T(1.5)", "an unexpected character `.`"),
        ("X=A: has s T(-)", "a bad integer `-`"),
        ("X=A: has s T & s U", "an unexpected character `&`"),
    ];
    for (t, want) in cases {
        let e = err(t);
        assert!(
            e.contains(want),
            "conformance: slice test: `{t}`: `{e}` lacks `{want}`"
        );
        assert!(
            e.starts_with("slice `"),
            "conformance: slice test: `{t}`: `{e}`"
        );
    }
}

// ----------------------------------------------------------------- matching --

const T1: &str = r#"{"s":{"t":"T","f":[1]}}"#;

#[test]
fn has_and_no() {
    let w = format!("[{T1}]");
    yes("X=A: has s T", &[("A", &w)]);
    yes("X=A: has s T(1)", &[("A", &w)]);
    no("X=A: has s T(2)", &[("A", &w)]);
    // direction matters
    no("X=A: has r T", &[("A", &w)]);
    yes("X=A: no r T", &[("A", &w)]);
    no("X=A: no s T", &[("A", &w)]);
    yes("X=A: no s U", &[("A", &w)]);
    // the empty word
    no("X=A: has s T", &[("A", "[]")]);
    yes("X=A: no s T", &[("A", "[]")]);
}

#[test]
fn field_counts_and_values() {
    let w = r#"[{"s":{"t":"T","f":[1,"x",true,-3]}}]"#;
    yes(r#"X=A: has s T(1,"x",true,-3)"#, &[("A", w)]);
    yes("X=A: has s T(_,_,_,_)", &[("A", w)]);
    // too few / too many fields
    no("X=A: has s T(_,_,_)", &[("A", w)]);
    no("X=A: has s T(_,_,_,_,_)", &[("A", w)]);
    no("X=A: has s T()", &[("A", w)]);
    // a negative integer is not its absolute value; types are not coerced
    no(r#"X=A: has s T(1,"x",true,3)"#, &[("A", w)]);
    no(r#"X=A: has s T("1",_,_,_)"#, &[("A", w)]);
    no("X=A: has s T(1,x,_,_)", &[("A", w)]);
    no(r#"X=A: has s T(_,_,1,_)"#, &[("A", w)]);
    no(r#"X=A: has s T(_,_,false,_)"#, &[("A", w)]);
    // null
    let n = r#"[{"s":{"t":"T","f":[null]}}]"#;
    yes("X=A: has s T(null)", &[("A", n)]);
    no("X=A: has s T(null)", &[("A", w)]);
    no("X=A: has s T(0)", &[("A", n)]);
    // escaped strings compare unescaped
    let q = r#"[{"s":{"t":"T","f":["a\"b\\c"]}}]"#;
    yes(r#"X=A: has s T("a\"b\\c")"#, &[("A", q)]);
    no(r#"X=A: has s T("ab\\c")"#, &[("A", q)]);
}

#[test]
fn variants_with_and_without_fields() {
    let w = r#"[{"s":{"t":"T","f":[{"t":"Working","f":[1,{"t":"In","f":["k"]}]},{"t":"Unit","f":[]}]}}]"#;
    // a variant name alone: any fields
    yes("X=A: has s T(Working, Unit)", &[("A", w)]);
    // with fields: exactly those
    yes(r#"X=A: has s T(Working(1, In("k")), Unit())"#, &[("A", w)]);
    yes(r#"X=A: has s T(Working(_, In(_)), Unit)"#, &[("A", w)]);
    yes(r#"X=A: has s T(Working(_, In), _)"#, &[("A", w)]);
    no(r#"X=A: has s T(Working(1, In("j")), Unit)"#, &[("A", w)]);
    no("X=A: has s T(Working(1), Unit)", &[("A", w)]);
    no("X=A: has s T(Working(), Unit)", &[("A", w)]);
    no("X=A: has s T(Working, Unit(1))", &[("A", w)]);
    no("X=A: has s T(Idle, Unit)", &[("A", w)]);
    // a variant pattern against a scalar
    no(
        "X=A: has s T(_, _)",
        &[("A", r#"[{"s":{"t":"T","f":[1]}}]"#)],
    );
    no(
        "X=A: has s T(Working)",
        &[("A", r#"[{"s":{"t":"T","f":[1]}}]"#)],
    );
    // a unit tag written without `f`: `T()` and `T` match, `T(_)` does not
    let u = r#"[{"s":{"t":"T"}}]"#;
    yes("X=A: has s T()", &[("A", u)]);
    yes("X=A: has s T", &[("A", u)]);
    no("X=A: has s T(_)", &[("A", u)]);
    // the tag is a variant's name, not a scalar payload
    no("X=A: has s T", &[("A", r#"[{"s":"T"}]"#)]);
    no("X=A: has r T", &[("A", r#"[{"r":null}]"#)]);
}

const RA: &str = r#"{"r":{"t":"A","f":[]}}"#;
const SA: &str = r#"{"s":{"t":"A","f":[]}}"#;
const SB: &str = r#"{"s":{"t":"B","f":[]}}"#;
const RB: &str = r#"{"r":{"t":"B","f":[]}}"#;
const SX: &str = r#"{"s":{"t":"X","f":[]}}"#;
const RY: &str = r#"{"r":{"t":"Y","f":[]}}"#;

fn w(obs: &[&str]) -> String {
    format!("[{}]", obs.join(","))
}

#[test]
fn then_uses_the_first_occurrence() {
    // B after the first A only: the first A sees a later B; the last A does not.
    let word = w(&[SA, SB, SA]);
    yes("X=P: s A then s B", &[("P", &word)]);
    // B only before the first A: no.
    no("X=P: s A then s B", &[("P", &w(&[SB, SA]))]);
    // B strictly after: an A is not after itself.
    no("X=P: s A then s A", &[("P", &w(&[SA]))]);
    yes("X=P: s A then s A", &[("P", &w(&[SA, SB, SA]))]);
    // no A at all
    no("X=P: s A then s B", &[("P", &w(&[SB]))]);
}

#[test]
fn then_no_uses_the_first_occurrence() {
    // A B A: a B after the first A, so `then no` fails (the last A would see no B).
    no("X=P: s A then no s B", &[("P", &w(&[SA, SB, SA]))]);
    // B only before the first A: holds.
    yes("X=P: s A then no s B", &[("P", &w(&[SB, SA]))]);
    // no A: fails (the clause needs an A).
    no("X=P: s A then no s B", &[("P", &w(&[SX]))]);
    no("X=P: s A then no s B", &[("P", "[]")]);
    // a receive of B is not a send of B
    yes("X=P: s A then no s B", &[("P", &w(&[SA, RB]))]);
}

#[test]
fn step_stops_at_the_next_receive() {
    // the sends right after the first receive of A
    yes("X=P: r A step s B", &[("P", &w(&[RA, SB]))]);
    yes("X=P: r A step s B", &[("P", &w(&[RA, SX, SB]))]);
    // B after a later receive: not in A's step (`then` would hold)
    let word = w(&[RA, SX, RY, SB]);
    no("X=P: r A step s B", &[("P", &word)]);
    yes("X=P: r A then s B", &[("P", &word)]);
    // a `{"r":null}` receive also ends the step
    let word = w(&[RA, r#"{"r":null}"#, SB]);
    no("X=P: r A step s B", &[("P", &word)]);
    // first occurrence: the second A's step has B, the first A's does not
    let word = w(&[RA, SX, RA, SB]);
    no("X=P: r A step s B", &[("P", &word)]);
    // B before A
    no("X=P: r A step s B", &[("P", &w(&[SB, RA]))]);
    // a step from a send also ends at the next receive
    yes("X=P: s A step s B", &[("P", &w(&[SA, SX, SB, RY]))]);
    no("X=P: s A step s B", &[("P", &w(&[SA, RY, SB]))]);
    // the right pattern is a receive: never among the sends of the step
    no("X=P: r A step r B", &[("P", &w(&[RA, RB]))]);
}

#[test]
fn missing_role_fails_every_clause() {
    let word = w(&[SA]);
    yes("X=P: has s A", &[("P", &word)]);
    no("X=Q: has s A", &[("P", &word)]);
    // even `no`, whose word would trivially have no match
    no("X=Q: no s A", &[("P", &word)]);
    no("X=Q: s A then no s B", &[("P", &word)]);
    // a role whose word is not an array
    let l = r#"{"statuses":{"P":"done"},"words":{"P":{"s":1}},"counts":[]}"#;
    let got = parse("X=P: no s A").matches_line(l).unwrap();
    assert!(!got, "conformance: slice test: a word that is not an array");
    // no `words`
    let nowords = r#"{"statuses":{}}"#;
    let got = parse("X=P: no s A").matches_line(nowords).unwrap();
    assert!(!got, "conformance: slice test: no `words`");
}

#[test]
fn and_across_two_roles() {
    let p = w(&[SA, RB]);
    let q = w(&[RA, SB]);
    let words = [("P", p.as_str()), ("Q", q.as_str())];
    yes("X=P: s A then r B && Q: r A step s B", &words);
    yes("X=Q: has s B && P: has s A && P: no s B", &words);
    // one failing clause fails the slice, whichever position
    no("X=P: has s A && Q: has s A", &words);
    no("X=Q: has s A && P: has s A", &words);
    no("X=P: has s A && Q: has s B && R: no s A", &words);
    // clauses on one role are evaluated independently (not in sequence)
    yes("X=P: has r B && P: has s A", &words);
}

#[test]
fn not_json_is_an_error() {
    let got = parse("X=P: has s A").matches_line("{not json");
    assert!(got.is_err(), "conformance: slice test: not JSON accepted");
}

// ------------------------------------------------- escapes --

#[test]
fn escapes_newline_and_tab_decode() {
    let sl = parse(r#"E=A: has s T("a\nb\tc", "\"\\")"#);
    assert_eq!(
        sl.clauses,
        vec![(
            "A".to_owned(),
            Body::Has(s(
                "T",
                Some(vec![
                    Field::Str("a\nb\tc".into()),
                    Field::Str("\"\\".into()),
                ])
            ))
        )]
    );
    // JSON `\n` and `\t` in the line are a newline and a tab: they match the decoded pattern,
    // and the letters `n`/`t` (the old reading of `\n`, `\t`) do not.
    let tab = r#"[{"s":{"t":"T","f":["a\nb\tc","\"\\"]}}]"#;
    yes(r#"E=A: has s T("a\nb\tc", "\"\\")"#, &[("A", tab)]);
    no(r#"E=A: has s T("anbtc", "\"\\")"#, &[("A", tab)]);
    let letters = r#"[{"s":{"t":"T","f":["anbtc","\"\\"]}}]"#;
    no(r#"E=A: has s T("a\nb\tc", "\"\\")"#, &[("A", letters)]);
    // a pattern with a real newline character is the same string
    yes("E=A: has s T(\"a\nb\tc\", _)", &[("A", tab)]);
}

#[test]
fn unsupported_escapes_are_refused() {
    for (t, c) in [
        (r#"E=A: has s T("\A")"#, 'A'),
        (r#"E=A: has s T("\x41")"#, 'x'),
        (r#"E=A: has s T("ok\r")"#, 'r'),
        (r#"E=A: has s T("\u0041")"#, 'u'),
        (r#"E=A: has s T("\'")"#, '\''),
    ] {
        let e = err(t);
        let want = format!("an unsupported escape `\\{c}`");
        assert!(
            e.contains(&want),
            "conformance: slice test: `{t}`: `{e}` lacks `{want}`"
        );
        assert!(
            e.starts_with("slice `E`: "),
            "conformance: slice test: `{t}`: `{e}`"
        );
    }
    // a backslash at the end is still an unterminated string
    let e = err("E=A: has s T(\"a\\");
    assert!(
        e.contains("an unterminated string"),
        "conformance: slice test: `{e}`"
    );
}
