//! Coverage slices.
//!
//! The inclusion join (implementation ⊆ specification) cannot fail an implementation that never
//! produces a behaviour the specification allows but a situation requires to be possible. A
//! *coverage slice* names the specification lines where that behaviour happens; `conf-join --cover`
//! joins the slice in the reverse direction (slice ⊆ implementation) and reports how many of its
//! lines the implementation reaches.
//!
//! A slice is `NAME=CLAUSE && CLAUSE ...`; every clause must hold of a line. A clause constrains one
//! role's word, `ROLE: BODY`, where BODY is one of
//! - `has P`: the word has an observation matching `P`;
//! - `no P`: it has none;
//! - `A then B`: it has an `A`, and a `B` after the first `A`;
//! - `A then no B`: it has an `A`, and no `B` after the first `A`;
//! - `A step B`: it has an `A`, and a `B` among the sends after the first `A` up to the next
//!   receive (the sends of the step that handles `A`).
//!
//! A pattern is `s TAG` or `r TAG` (a send or a receive of that tag, any fields), or
//! `s TAG(F, ...)` with exactly that many fields, each `_` (any value), an integer, a string in
//! double quotes (escapes `\"`, `\\`, `\n`, `\t`; any other escape is refused), `true`, `false`, `null`,
//! or a variant `NAME` (any fields) or `NAME(F, ...)`.
//! Example: `R2=server: no s Status(_,_,Working,false) && server: no s
//! Status(_,_,AuthRequired,false) && server: r Completed("t1") step s StreamClose(1)`.
//!
//! The predicate reads the exported line itself (`{"statuses":..,"words":{ROLE:[{"s":{"t":TAG,
//! "f":[..]}}, {"r":..}, ..]}}`), in the word's order. A role the line lacks fails every clause on it.

use serde_json::Value;

/// One field of a pattern.
#[derive(Clone, Debug, PartialEq)]
enum Field {
    Any,
    Int(i64),
    Str(String),
    Bool(bool),
    Null,
    /// A variant `{"t":NAME,"f":[..]}`; `None`: any fields.
    Variant(String, Option<Vec<Field>>),
}

/// A send or receive of a tag, with its fields or any.
#[derive(Clone, Debug, PartialEq)]
struct Pat {
    send: bool,
    tag: String,
    fields: Option<Vec<Field>>,
}

#[derive(Clone, Debug, PartialEq)]
enum Body {
    Has(Pat),
    No(Pat),
    Then(Pat, Pat),
    ThenNo(Pat, Pat),
    Step(Pat, Pat),
}

/// A named coverage slice.
#[derive(Clone, Debug, PartialEq)]
pub struct Slice {
    pub name: String,
    clauses: Vec<(String, Body)>,
}

impl Slice {
    /// Parses `NAME=CLAUSE && ...`.
    pub fn parse(text: &str) -> Result<Slice, String> {
        let (name, rest) = text
            .split_once('=')
            .ok_or_else(|| format!("slice `{text}`: no `NAME=`"))?;
        let name = name.trim();
        if name.is_empty()
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        {
            return Err(format!(
                "slice `{text}`: the name must be letters, digits, `_` or `-`"
            ));
        }
        let toks = lex(rest).map_err(|e| format!("slice `{name}`: {e}"))?;
        let mut p = Parser { toks, at: 0 };
        let mut clauses = vec![p.clause().map_err(|e| format!("slice `{name}`: {e}"))?];
        while p.eat(&Tok::And) {
            clauses.push(p.clause().map_err(|e| format!("slice `{name}`: {e}"))?);
        }
        if p.at != p.toks.len() {
            return Err(format!(
                "slice `{name}`: unexpected `{}`",
                p.toks[p.at].show()
            ));
        }
        Ok(Slice {
            name: name.to_owned(),
            clauses,
        })
    }

    /// Whether the exported line (its JSON text) is in the slice.
    pub fn matches_line(&self, line: &str) -> Result<bool, String> {
        let v: Value = serde_json::from_str(line).map_err(|e| format!("not JSON: {e}"))?;
        Ok(self.matches(&v))
    }

    /// Whether the parsed line is in the slice.
    pub fn matches(&self, line: &Value) -> bool {
        self.clauses.iter().all(|(role, body)| {
            let Some(Value::Array(word)) = line.get("words").and_then(|w| w.get(role)) else {
                return false;
            };
            body_holds(body, word)
        })
    }
}

fn body_holds(body: &Body, word: &[Value]) -> bool {
    let first = |p: &Pat| word.iter().position(|e| pat_matches(p, e));
    match body {
        Body::Has(p) => first(p).is_some(),
        Body::No(p) => first(p).is_none(),
        Body::Then(a, b) => {
            first(a).is_some_and(|i| word[i + 1..].iter().any(|e| pat_matches(b, e)))
        }
        Body::ThenNo(a, b) => {
            first(a).is_some_and(|i| !word[i + 1..].iter().any(|e| pat_matches(b, e)))
        }
        Body::Step(a, b) => first(a).is_some_and(|i| {
            word[i + 1..]
                .iter()
                .take_while(|e| e.get("r").is_none())
                .any(|e| pat_matches(b, e))
        }),
    }
}

fn pat_matches(p: &Pat, obs: &Value) -> bool {
    let Some(e) = obs.get(if p.send { "s" } else { "r" }) else {
        return false;
    };
    if e.get("t").and_then(Value::as_str) != Some(p.tag.as_str()) {
        return false;
    }
    match &p.fields {
        None => true,
        Some(fs) => fields_match(fs, e.get("f")),
    }
}

fn fields_match(fs: &[Field], f: Option<&Value>) -> bool {
    match f {
        Some(Value::Array(vs)) => {
            vs.len() == fs.len() && fs.iter().zip(vs).all(|(p, v)| field_matches(p, v))
        }
        // A unit variant may be written without `f`.
        None => fs.is_empty(),
        _ => false,
    }
}

fn field_matches(p: &Field, v: &Value) -> bool {
    match p {
        Field::Any => true,
        Field::Int(i) => v.as_i64() == Some(*i),
        Field::Str(s) => v.as_str() == Some(s.as_str()),
        Field::Bool(b) => v.as_bool() == Some(*b),
        Field::Null => v.is_null(),
        Field::Variant(name, fs) => {
            v.get("t").and_then(Value::as_str) == Some(name.as_str())
                && fs.as_ref().is_none_or(|fs| fields_match(fs, v.get("f")))
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Ident(String),
    Int(i64),
    Str(String),
    Open,
    Close,
    Comma,
    Colon,
    And,
}

impl Tok {
    fn show(&self) -> String {
        match self {
            Tok::Ident(s) => s.clone(),
            Tok::Int(i) => i.to_string(),
            Tok::Str(s) => format!("\"{s}\""),
            Tok::Open => "(".into(),
            Tok::Close => ")".into(),
            Tok::Comma => ",".into(),
            Tok::Colon => ":".into(),
            Tok::And => "&&".into(),
        }
    }
}

fn lex(s: &str) -> Result<Vec<Tok>, String> {
    let c: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        match ch {
            ' ' | '\t' | '\n' => i += 1,
            '(' => (out.push(Tok::Open), i += 1).1,
            ')' => (out.push(Tok::Close), i += 1).1,
            ',' => (out.push(Tok::Comma), i += 1).1,
            ':' => (out.push(Tok::Colon), i += 1).1,
            '&' if c.get(i + 1) == Some(&'&') => (out.push(Tok::And), i += 2).1,
            '"' => {
                let mut t = String::new();
                i += 1;
                loop {
                    match c.get(i) {
                        None => return Err("an unterminated string".into()),
                        Some('"') => break,
                        Some('\\') => {
                            t.push(match c.get(i + 1) {
                                None => return Err("an unterminated string".into()),
                                Some('"') => '"',
                                Some('\\') => '\\',
                                Some('n') => '\n',
                                Some('t') => '\t',
                                Some(x) => {
                                    return Err(format!(
                                        "an unsupported escape `\\{x}` (only \\\", \\\\, \\n, \\t)"
                                    ))
                                }
                            });
                            i += 2;
                        }
                        Some(x) => {
                            t.push(*x);
                            i += 1;
                        }
                    }
                }
                i += 1;
                out.push(Tok::Str(t));
            }
            '-' | '0'..='9' => {
                let start = i;
                i += 1;
                while i < c.len() && c[i].is_ascii_digit() {
                    i += 1;
                }
                let t: String = c[start..i].iter().collect();
                out.push(Tok::Int(
                    t.parse().map_err(|_| format!("a bad integer `{t}`"))?,
                ));
            }
            x if x.is_alphabetic() || x == '_' => {
                let start = i;
                while i < c.len()
                    && (c[i].is_alphanumeric() || c[i] == '_' || c[i] == '-' || c[i] == '.')
                {
                    i += 1;
                }
                out.push(Tok::Ident(c[start..i].iter().collect()));
            }
            x => return Err(format!("an unexpected character `{x}`")),
        }
    }
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    at: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.at)
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == Some(t) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn eat_word(&mut self, w: &str) -> bool {
        self.eat(&Tok::Ident(w.to_owned()))
    }

    fn ident(&mut self, what: &str) -> Result<String, String> {
        match self.toks.get(self.at) {
            Some(Tok::Ident(s)) => {
                self.at += 1;
                Ok(s.clone())
            }
            Some(t) => Err(format!("expected {what}, found `{}`", t.show())),
            None => Err(format!("expected {what} at the end")),
        }
    }

    fn clause(&mut self) -> Result<(String, Body), String> {
        let role = self.ident("a role")?;
        if !self.eat(&Tok::Colon) {
            return Err(format!("expected `:` after the role `{role}`"));
        }
        let body = if self.eat_word("has") {
            Body::Has(self.pat()?)
        } else if self.eat_word("no") {
            Body::No(self.pat()?)
        } else {
            let a = self.pat()?;
            if self.eat_word("then") {
                if self.eat_word("no") {
                    Body::ThenNo(a, self.pat()?)
                } else {
                    Body::Then(a, self.pat()?)
                }
            } else if self.eat_word("step") {
                Body::Step(a, self.pat()?)
            } else {
                return Err(
                    "expected `then` or `step` after a pattern (or `has`/`no` before it)".into(),
                );
            }
        };
        Ok((role, body))
    }

    fn pat(&mut self) -> Result<Pat, String> {
        let send = match self.ident("`s` or `r`")?.as_str() {
            "s" => true,
            "r" => false,
            x => return Err(format!("expected `s` or `r`, found `{x}`")),
        };
        let tag = self.ident("a tag")?;
        let fields = if self.eat(&Tok::Open) {
            Some(self.fields()?)
        } else {
            None
        };
        Ok(Pat { send, tag, fields })
    }

    /// The fields after `(`, through `)`.
    fn fields(&mut self) -> Result<Vec<Field>, String> {
        let mut out = Vec::new();
        if self.eat(&Tok::Close) {
            return Ok(out);
        }
        loop {
            out.push(self.field()?);
            if self.eat(&Tok::Close) {
                return Ok(out);
            }
            if !self.eat(&Tok::Comma) {
                return Err("expected `,` or `)` in a field list".into());
            }
        }
    }

    fn field(&mut self) -> Result<Field, String> {
        match self.toks.get(self.at).cloned() {
            Some(Tok::Int(i)) => {
                self.at += 1;
                Ok(Field::Int(i))
            }
            Some(Tok::Str(s)) => {
                self.at += 1;
                Ok(Field::Str(s))
            }
            Some(Tok::Ident(s)) => {
                self.at += 1;
                Ok(match s.as_str() {
                    "_" => Field::Any,
                    "true" => Field::Bool(true),
                    "false" => Field::Bool(false),
                    "null" => Field::Null,
                    _ => {
                        let fs = if self.eat(&Tok::Open) {
                            Some(self.fields()?)
                        } else {
                            None
                        };
                        Field::Variant(s, fs)
                    }
                })
            }
            Some(t) => Err(format!("expected a field, found `{}`", t.show())),
            None => Err("expected a field at the end".into()),
        }
    }
}

#[cfg(test)]
#[path = "slice_tests.rs"]
mod tests;
