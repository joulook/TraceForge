//! `J3` and `G1`: TraceForge's side of the compact summary interchange format,
//! version 1 (`plan/jmc-must/SUMMARY-FORMAT.md`), for any Must program.
//!
//! - **The generic encoder** (G1-1): a value's canonical form is parsed from its
//!   derived `Debug` rendering ([`encode_generic`]): a struct, tuple struct or
//!   variant becomes `{"t":<name>,"f":[…]}`, lists, sets (sorted), integers,
//!   strings and booleans as the format says, a `ThreadId` its role name;
//!   anything else is refused with the value's type. Maps are refused; an
//!   empty `{}` (an empty set or an empty map) is a set only where the message
//!   type's declared shape says so (`conformance::shape`). Preconditions: the
//!   text `ThreadId { opaque_id: N }` is reserved; a value's `Debug` agrees with
//!   its `PartialEq`. No per-program encoder exists.
//! - **The exporter** (G1-3): [`export`] enumerates the program once as a
//!   specification with its own sink, which fills a `SetIndex` exactly as the
//!   stateful engine's specification sink does and records the thread names;
//!   after the run every entry is encoded and written, `n` omitted. No engine
//!   changes.
//! - **The reader and the join** (J3-3): [`conf_join`] reads two files, inserts
//!   the specification's summaries into a `SetIndex` and queries each
//!   implementation summary with `SetIndex::covers`; the command `conf-join`
//!   (`src/bin/conf-join.rs`) prints its [`JoinReport`].
//!
//! **Compression** (`N2`, `summary_io.rs`): a file written to a path ending in
//! `.gz` is gzip-compressed, and every file read is decompressed when its first
//! two bytes are the gzip magic; the lines are the same either way.
//!
//! The writer and the reader render a summary line through one function
//! ([`render_line`]), so a file TraceForge writes is in the reader's normal form
//! (ruling Q8). The text a user reads — the errors' `Display`, the decoded
//! value's, and `JoinReport::render` — is in `report.rs`, the one rendering
//! module (S5 criterion 1).

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use serde_json::Value;

use crate::conformance::compact::{CompactSummary, Covers, OrdCounts, SetIndex};
use crate::conformance::config::{ConfConfig, IndexKind};
use crate::conformance::ctx::{CompletionSink, ConfMode, DiagnosticReason, SinkVerdict};
use crate::conformance::morphism::Status;
use crate::conformance::obs::Obs;
use crate::conformance::report::SearchEnd;
use crate::conformance::sig::Sig;
use crate::conformance::stateful;
use crate::conformance::summary_io;
use crate::exec_graph::ExecutionGraph;
use crate::msg::Val;
use crate::must::MustState;
use crate::ConsType;

// ---------------------------------------------------------------- encoder --

/// A JSON string literal, `serde_json`'s escaping.
pub(crate) fn json_string(s: &str) -> String {
    serde_json::to_string(s).expect("conformance: a string always serialises")
}

// -------------------------------------------------------- generic encoder --

/// `G1`: a run's thread names, by the number of `ThreadId` (its `Display` is
/// `t<N>`, its derived `Debug` `ThreadId { opaque_id: N }`), recorded by the
/// export's sink from every explored graph.
pub(crate) type ThreadNames = HashMap<u32, ThreadName>;

thread_local! {
    /// Set whenever an encoding reads a thread's name (`export --stream`: a line whose encoding
    /// depends on the run's names is rendered at the end, as the in-memory export renders all).
    static THREAD_TOUCHED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// What the explored graphs say about one thread's name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ThreadName {
    Named(String),
    Unnamed,
    /// Two graphs named the thread differently.
    Conflict(String, String),
}

/// Records every thread of `g` into `names`.
pub(crate) fn record_thread_names(g: &ExecutionGraph, names: &mut ThreadNames) {
    for tid in g.thread_ids() {
        let Some(n) = tid
            .to_string()
            .strip_prefix('t')
            .and_then(|d| d.parse::<u32>().ok())
        else {
            continue;
        };
        let seen = match g.thread_name(tid) {
            Some(s) => ThreadName::Named(s.to_string()),
            None => ThreadName::Unnamed,
        };
        match names.get(&n) {
            None => {
                names.insert(n, seen);
            }
            Some(old) if *old == seen => {}
            Some(ThreadName::Conflict(..)) => {}
            Some(old) => {
                let label = |t: &ThreadName| match t {
                    ThreadName::Named(s) => s.clone(),
                    _ => "(unnamed)".to_string(),
                };
                let c = ThreadName::Conflict(label(old), label(&seen));
                names.insert(n, c);
            }
        }
    }
}

/// A value parsed from its derived `Debug` rendering (G1-1).
enum DbgVal {
    Int(i128),
    Bool(bool),
    Str(String),
    /// A struct, a tuple struct or an enum variant; a unit one has no fields.
    Named(String, Vec<DbgVal>),
    List(Vec<DbgVal>),
    /// `{a, b}`; also an empty `{}`, which an empty map prints too: the
    /// declared shape decides ([`check_braces`]).
    Set(Vec<DbgVal>),
    /// The reserved shape `ThreadId { opaque_id: N }` (P2).
    Thread(u32),
}

/// Why a rendering has no canonical form.
enum DbgError {
    /// Text outside the derived-`Debug` grammar, at this byte offset.
    Unparsed(usize),
    /// A form the format refuses, named.
    Refused(&'static str),
    /// A `ThreadId` without a role name in this run.
    Thread(String),
    /// A visible payload violates its declared role restrictions.
    PayloadThread(String),
}

/// Most distinct `Debug` texts whose parse [`parse_dbg`] keeps per thread.
const DBG_CACHE_ENTRIES: usize = 1 << 16;

/// Longest `Debug` text [`parse_dbg`] keeps (bytes): with [`DBG_CACHE_ENTRIES`] it bounds the keys at
/// 64 MiB per thread (the parsed trees, bounded by their texts, and the map's overhead come on top,
/// per live thread); a longer text is parsed every time.
const DBG_CACHE_TEXT: usize = 1 << 10;

thread_local! {
    /// The parse of a value's `Debug` text, by the text (a pure function of it, so
    /// it is shared by every run on the thread). Only complete parses are kept; the rendering with
    /// thread names and the payload check, which depend on the execution, are not cached.
    static DBG_CACHE: std::cell::RefCell<HashMap<String, std::rc::Rc<DbgVal>>> =
        std::cell::RefCell::new(HashMap::new());
}

/// `text` parsed as a whole (as `DbgParser::value` with the whole text consumed), from the cache
/// when it was parsed before on this thread. A parse error is the parser's, never cached.
fn parse_dbg(text: &str) -> Result<std::rc::Rc<DbgVal>, DbgError> {
    if let Some(v) = DBG_CACHE.with(|c| c.borrow().get(text).cloned()) {
        return Ok(v);
    }
    let mut p = DbgParser { s: text, pos: 0 };
    let x = p.value()?;
    if p.pos != text.len() {
        return Err(DbgError::Unparsed(p.pos));
    }
    let x = std::rc::Rc::new(x);
    DBG_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() < DBG_CACHE_ENTRIES && text.len() <= DBG_CACHE_TEXT {
            c.insert(text.to_owned(), std::rc::Rc::clone(&x));
        }
    });
    Ok(x)
}

/// Test-only: the entries [`parse_dbg`] holds on this thread, and whether it holds `text`.
#[cfg(test)]
pub(crate) fn dbg_cache_probe(text: &str) -> (usize, bool) {
    DBG_CACHE.with(|c| {
        let c = c.borrow();
        (c.len(), c.contains_key(text))
    })
}

/// The parser of derived `Debug` text: its separators are exactly `", "` and
/// `": "`, a braced body is `" { "` … `" }"`; anything else refuses.
struct DbgParser<'a> {
    s: &'a str,
    pos: usize,
}

impl<'a> DbgParser<'a> {
    fn rest(&self) -> &'a str {
        &self.s[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn eat(&mut self, lit: &str) -> bool {
        if self.rest().starts_with(lit) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn want(&mut self, lit: &str) -> Result<(), DbgError> {
        if self.eat(lit) {
            Ok(())
        } else {
            Err(DbgError::Unparsed(self.pos))
        }
    }

    /// The length of the identifier at the cursor (0 if none).
    fn ident_len(&self) -> usize {
        let mut chars = self.rest().char_indices();
        match chars.next() {
            Some((_, c)) if c == '_' || c.is_alphabetic() => {}
            _ => return 0,
        }
        chars
            .find(|(_, c)| !(*c == '_' || c.is_alphanumeric()))
            .map_or(self.rest().len(), |(i, _)| i)
    }

    fn value(&mut self) -> Result<DbgVal, DbgError> {
        match self.peek() {
            Some('"') => self.string().map(DbgVal::Str),
            Some('\'') => Err(DbgError::Refused("a char")),
            Some('[') => {
                self.pos += 1;
                self.seq("]").map(DbgVal::List)
            }
            Some('{') => self.brace(),
            Some('(') => Err(DbgError::Refused("an anonymous tuple")),
            Some(c) if c == '-' || c.is_ascii_digit() => self.number(),
            Some(c) if c == '_' || c.is_alphabetic() => self.named(),
            _ => Err(DbgError::Unparsed(self.pos)),
        }
    }

    /// `value (", " value)*` up to `close`, or nothing.
    fn seq(&mut self, close: &str) -> Result<Vec<DbgVal>, DbgError> {
        let mut out = Vec::new();
        if self.eat(close) {
            return Ok(out);
        }
        loop {
            out.push(self.value()?);
            if self.eat(close) {
                return Ok(out);
            }
            self.want(", ")?;
        }
    }

    fn brace(&mut self) -> Result<DbgVal, DbgError> {
        self.pos += 1;
        if self.eat("}") {
            // An empty set and an empty map print alike: `check_braces` decides.
            return Ok(DbgVal::Set(Vec::new()));
        }
        let first = self.value()?;
        if self.rest().starts_with(": ") {
            return Err(DbgError::Refused("a map"));
        }
        let mut out = vec![first];
        loop {
            if self.eat("}") {
                return Ok(DbgVal::Set(out));
            }
            self.want(", ")?;
            out.push(self.value()?);
        }
    }

    fn number(&mut self) -> Result<DbgVal, DbgError> {
        let start = self.pos;
        if self.rest().starts_with("-inf") {
            return Err(DbgError::Refused("a float"));
        }
        self.eat("-");
        let digits = self.rest().bytes().take_while(u8::is_ascii_digit).count();
        if digits == 0 {
            return Err(DbgError::Unparsed(self.pos));
        }
        self.pos += digits;
        if self.rest().starts_with("..") {
            return Err(DbgError::Refused("a range"));
        }
        if matches!(self.peek(), Some('.' | 'e' | 'E')) {
            return Err(DbgError::Refused("a float"));
        }
        self.s[start..self.pos]
            .parse::<i128>()
            .map(DbgVal::Int)
            .map_err(|_| DbgError::Refused("an integer outside signed 64 bits"))
    }

    fn named(&mut self) -> Result<DbgVal, DbgError> {
        let len = self.ident_len();
        let ident = &self.s[self.pos..self.pos + len];
        self.pos += len;
        match ident {
            "true" => return Ok(DbgVal::Bool(true)),
            "false" => return Ok(DbgVal::Bool(false)),
            "NaN" | "inf" => return Err(DbgError::Refused("a float")),
            _ => {}
        }
        if self.eat("(") {
            let fields = self.seq(")")?;
            return Ok(DbgVal::Named(ident.to_string(), fields));
        }
        if self.eat(" { ") {
            let mut names = Vec::new();
            let mut fields = Vec::new();
            loop {
                if self.rest().starts_with("..") {
                    return Err(DbgError::Refused("`..` (a non-exhaustive rendering)"));
                }
                let flen = self.ident_len();
                if flen == 0 {
                    return Err(DbgError::Unparsed(self.pos));
                }
                names.push(&self.s[self.pos..self.pos + flen]);
                self.pos += flen;
                self.want(": ")?;
                fields.push(self.value()?);
                if self.eat(" }") {
                    break;
                }
                self.want(", ")?;
            }
            if ident == "ThreadId" && names == ["opaque_id"] {
                // P2: the reserved shape of TraceForge's `ThreadId`.
                return match fields.as_slice() {
                    [DbgVal::Int(n)] => u32::try_from(*n)
                        .map(DbgVal::Thread)
                        .map_err(|_| DbgError::Unparsed(self.pos)),
                    _ => Err(DbgError::Unparsed(self.pos)),
                };
            }
            return Ok(DbgVal::Named(ident.to_string(), fields));
        }
        if matches!(self.peek(), Some('<' | ':')) {
            return Err(DbgError::Unparsed(self.pos));
        }
        Ok(DbgVal::Named(ident.to_string(), Vec::new()))
    }

    /// A derived-`Debug` string: the escapes `\0 \t \r \n \\ \" \' \u{…}`
    /// (rustc renders every other non-printable character as `\u{…}`).
    fn string(&mut self) -> Result<String, DbgError> {
        self.pos += 1;
        let mut out = String::new();
        loop {
            let at = self.pos;
            let c = self.peek().ok_or(DbgError::Unparsed(at))?;
            self.pos += c.len_utf8();
            match c {
                '"' => return Ok(out),
                '\\' => {
                    let e = self.peek().ok_or(DbgError::Unparsed(at))?;
                    self.pos += e.len_utf8();
                    match e {
                        '0' => out.push('\0'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        'n' => out.push('\n'),
                        '\\' => out.push('\\'),
                        '"' => out.push('"'),
                        '\'' => out.push('\''),
                        'u' => {
                            self.want("{").map_err(|_| DbgError::Unparsed(at))?;
                            let hex = self
                                .rest()
                                .bytes()
                                .take_while(u8::is_ascii_hexdigit)
                                .count();
                            if !(1..=6).contains(&hex) {
                                return Err(DbgError::Unparsed(at));
                            }
                            let code = u32::from_str_radix(&self.s[self.pos..self.pos + hex], 16)
                                .map_err(|_| DbgError::Unparsed(at))?;
                            self.pos += hex;
                            self.want("}").map_err(|_| DbgError::Unparsed(at))?;
                            out.push(char::from_u32(code).ok_or(DbgError::Unparsed(at))?);
                        }
                        _ => return Err(DbgError::Unparsed(at)),
                    }
                }
                c => out.push(c),
            }
        }
    }
}

/// The value key of a value whose type has no registered or
/// fixed hasher (`Sig::value_key`). The `Debug` rendering is parsed by G1's
/// grammar and the parsed form hashed, a set's elements in sorted order of
/// their own hashes (as G1 sorts them), so two values whose renderings differ
/// only in a set's iteration order (`HashSet`, `HashMap`) get one key. `None`
/// for a rendering outside the grammar (a float, a hand-written `Debug`): the
/// caller keeps the constant key there. Thread ids are hashed by number; no
/// name is read, so the key leaves the export's thread bookkeeping alone.
pub(crate) fn rendering_key(v: &Val) -> Option<u64> {
    use std::hash::{Hash, Hasher};
    fn walk(v: &DbgVal, h: &mut std::collections::hash_map::DefaultHasher) {
        match v {
            DbgVal::Int(i) => (0u8, *i).hash(h),
            DbgVal::Bool(b) => (1u8, *b).hash(h),
            DbgVal::Str(s) => (2u8, s).hash(h),
            DbgVal::Named(tag, fields) => {
                (3u8, tag, fields.len()).hash(h);
                fields.iter().for_each(|f| walk(f, h));
            }
            DbgVal::List(items) => {
                (4u8, items.len()).hash(h);
                items.iter().for_each(|x| walk(x, h));
            }
            DbgVal::Set(items) => {
                let mut keys: Vec<u64> = items
                    .iter()
                    .map(|x| {
                        let mut e = std::collections::hash_map::DefaultHasher::new();
                        walk(x, &mut e);
                        e.finish()
                    })
                    .collect();
                keys.sort_unstable();
                (5u8, keys).hash(h);
            }
            DbgVal::Thread(n) => (6u8, *n).hash(h),
        }
    }
    let text = format!("{:?}", &*v.val);
    let mut p = DbgParser { s: &text, pos: 0 };
    let x = p.value().ok()?;
    if p.pos != text.len() {
        return None;
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    walk(&x, &mut h);
    Some(h.finish())
}

/// The canonical bytes of a parsed value (G1-1).
fn render_dbg(
    v: &DbgVal, threads: &ThreadNames, out: &mut String,
) -> Result<(), DbgError> {
    match v {
        DbgVal::Int(i) => {
            let i = i64::try_from(*i)
                .map_err(|_| DbgError::Refused("an integer outside signed 64 bits"))?;
            out.push_str(&i.to_string());
        }
        DbgVal::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        DbgVal::Str(s) => out.push_str(&json_string(s)),
        DbgVal::Named(tag, fields) => {
            out.push_str("{\"t\":");
            out.push_str(&json_string(tag));
            out.push_str(",\"f\":[");
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                render_dbg(f, threads, out)?;
            }
            out.push_str("]}");
        }
        DbgVal::List(items) => {
            out.push('[');
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                render_dbg(x, threads, out)?;
            }
            out.push(']');
        }
        DbgVal::Set(items) => {
            let mut enc = Vec::with_capacity(items.len());
            for x in items {
                let mut s = String::new();
                render_dbg(x, threads, &mut s)?;
                enc.push(s);
            }
            // Sorted by the encoded bytes; two equal encodings break P3.
            enc.sort_unstable();
            if enc.windows(2).any(|w| w[0] == w[1]) {
                return Err(DbgError::Refused("a set with two equal encodings"));
            }
            out.push('[');
            out.push_str(&enc.join(","));
            out.push(']');
        }
        DbgVal::Thread(n) => {
            THREAD_TOUCHED.with(|t| t.set(true));
            match threads.get(n) {
                Some(ThreadName::Named(name)) => {
                    out.push_str(&json_string(name));
                }
                Some(ThreadName::Unnamed) => {
                    return Err(DbgError::Thread(format!("thread t{n} has no name")));
                }
                Some(ThreadName::Conflict(a, b)) => {
                    return Err(DbgError::Thread(format!(
                        "thread t{n} is named `{a}` in one graph and `{b}` in another"
                    )));
                }
                None => {
                    return Err(DbgError::Thread(format!("t{n} is not a thread of the run")));
                }
            }
        }
    }
    Ok(())
}

/// Whether `v` holds a `{}`, which needs the declared shape.
fn has_empty_brace(v: &DbgVal) -> bool {
    match v {
        DbgVal::Set(items) if items.is_empty() => true,
        DbgVal::Set(items) | DbgVal::List(items) | DbgVal::Named(_, items) => {
            items.iter().any(has_empty_brace)
        }
        _ => false,
    }
}

/// The refusal of a `{}` the declared shape does not make a set.
const UNDECLARED_BRACE: &str = "an empty `{}` whose type is not declared a set (an empty set and an \
     empty map print alike: derive `SummaryShape` for the message type and call \
     `traceforge::conformance::declare`)";

/// Each `{}` in `v` against the declared shape `s`: an empty set where `s` has a
/// set, refused where it has a map ("a map", as every map) or nothing known.
/// Where the parsed value and the shape disagree (a hand-written `Debug`), the
/// rest is unknown.
///
/// `undeclared_as_set`: an undescribed `{}` is an empty set instead of refused.
fn check_braces(
    v: &DbgVal, s: &crate::conformance::shape::Shape, undeclared_as_set: bool,
) -> Result<(), DbgError> {
    use crate::conformance::shape::Shape;
    let each = |items: &[DbgVal], f: &dyn Fn(usize) -> Shape| -> Result<(), DbgError> {
        for (k, x) in items.iter().enumerate() {
            if has_empty_brace(x) {
                check_braces(x, &f(k), undeclared_as_set)?;
            }
        }
        Ok(())
    };
    match v {
        DbgVal::Set(items) => match s {
            Shape::Set(elem) => each(items, &|_| elem()),
            Shape::Map => Err(DbgError::Refused("a map")),
            _ if items.is_empty() && !undeclared_as_set => Err(DbgError::Refused(UNDECLARED_BRACE)),
            _ if items.is_empty() => Ok(()),
            _ => each(items, &|_| Shape::Opaque),
        },
        DbgVal::List(items) => match s {
            Shape::List(elem) => each(items, &|_| elem()),
            _ => each(items, &|_| Shape::Opaque),
        },
        DbgVal::Named(tag, fields) => {
            let declared = match s {
                Shape::Record(name, fs) if *name == tag.as_str() && fs.len() == fields.len() => Some(fs),
                Shape::Variants(vs) => vs
                    .iter()
                    .find(|(name, fs)| *name == tag.as_str() && fs.len() == fields.len())
                    .map(|(_, fs)| fs),
                _ => None,
            };
            match declared {
                Some(fs) => each(fields, &|k| fs[k]()),
                None => each(fields, &|_| Shape::Opaque),
            }
        }
        _ => Ok(()),
    }
}

/// Check only the new restrictions, using the execution that holds this payload.
/// Unknown and unnamed identities are left to the legacy encoder.
fn check_payload(v: &DbgVal, g: &ExecutionGraph, roles: &[String]) -> Result<(), DbgError> {
    match v {
        DbgVal::Thread(n) if *n != 0 => {
            if let Some(tid) = g.thread_ids().into_iter().find(|t| u32::from(*t) == *n) {
                if g.is_thread_daemon(tid) {
                    return Err(DbgError::PayloadThread(format!("thread t{n} is a daemon")));
                }
                if let Some(name) = g.thread_name(tid) {
                    if !roles.iter().any(|r| r == name) {
                        return Err(DbgError::PayloadThread(format!(
                            "thread t{n} named `{name}` is not declared payload-nameable"
                        )));
                    }
                }
            }
        }
        DbgVal::Named(_, fields) | DbgVal::List(fields) | DbgVal::Set(fields) => {
            for f in fields {
                check_payload(f, g, roles)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Sequential export validates before deduplication loses the execution context.
/// It does not render values or lines; legacy encoding errors remain deferred.
/// Of an execution's payload faults, the one with the smallest [`FaultKey`].
pub(crate) fn payload_fault(
    sig: &Sig, g: &ExecutionGraph, visible: &[String], roles: &[String],
) -> Option<(FaultKey, ExportError)> {
    let mut least: Option<(FaultKey, ExportError)> = None;
    for name in visible {
        for obs in sig.word(name) {
            let v = match obs {
                Obs::Send(v) | Obs::Recv(Some(v)) => v,
                Obs::Recv(None) => continue,
            };
            let text = format!("{:?}", &*v.val);
            if let Ok(parsed) = parse_dbg(&text) {
                if let Err(DbgError::PayloadThread(reason)) = check_payload(&parsed, g, roles) {
                    let e = ExportError::PayloadThread {
                        type_name: v.type_name.clone(),
                        reason,
                    };
                    keep_least(&mut least, FaultKey::of_value(v, &e, name), e);
                }
            }
        }
    }
    least
}

// ----------------------------------------------------------- the reported fault --

/// Where a fault sits, the order among faults of one kind: the offending value's `Debug`
/// rendering (its "line"; a collision's own line), the byte offset where parsing stopped
/// (`Unparsed`; 0 otherwise), then the name of the visible thread whose observation holds the
/// value ("" for a collision). Compared field by field, so the order is total.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct FaultKey {
    line: String,
    column: usize,
    thread: String,
}

impl FaultKey {
    /// The key of an encoding or payload fault of value `v`, observed by `thread`.
    pub(crate) fn of_value(v: &Val, e: &ExportError, thread: &str) -> Self {
        let (line, column) = match e {
            ExportError::Unparsed { rendering, at, .. } => (rendering.clone(), *at),
            ExportError::Refused { rendering, .. } => (rendering.clone(), 0),
            _ => (format!("{:?}", &*v.val), 0),
        };
        FaultKey {
            line,
            column,
            thread: thread.to_owned(),
        }
    }

    /// The key of a collision: its line.
    pub(crate) fn of_line(line: &str) -> Self {
        FaultKey {
            line: line.to_owned(),
            column: 0,
            thread: String::new(),
        }
    }
}

/// Keeps in `least` the fault with the smaller key; equal keys keep the smaller refusal text, so
/// the choice never depends on the order the faults are met.
fn keep_least(least: &mut Option<(FaultKey, ExportError)>, key: FaultKey, e: ExportError) {
    let smaller = match least {
        None => true,
        Some((k, old)) => match key.cmp(k) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Greater => false,
            std::cmp::Ordering::Equal => e.to_string() < old.to_string(),
        },
    };
    if smaller {
        *least = Some((key, e));
    }
}

/// The kinds of fault an export collects over its run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FaultKind {
    /// A value that does not encode, in a line that reads no thread's name.
    Encoding,
    /// A value that does not encode, in a line that reads a thread's name (`--stream` renders
    /// such lines at the end, with the run's names).
    NamedEncoding,
    /// Two entries rendering one line.
    Collision,
    /// A visible payload naming a thread its declaration does not allow.
    Payload,
}

/// Per kind, the least fault met so far. Every export path (sequential, partitioned; in memory,
/// `--stream`) collects into one and reports [`FaultSet::resolve`]: the kind first by the
/// sequential export's precedence for the mode, then the least key. So the refusal does not
/// depend on the exploration order, the thread count or the partition.
#[derive(Default)]
pub(crate) struct FaultSet {
    encoding: Option<(FaultKey, ExportError)>,
    named_encoding: Option<(FaultKey, ExportError)>,
    collision: Option<(FaultKey, ExportError)>,
    payload: Option<(FaultKey, ExportError)>,
}

impl FaultSet {
    fn slot(&mut self, kind: FaultKind) -> &mut Option<(FaultKey, ExportError)> {
        match kind {
            FaultKind::Encoding => &mut self.encoding,
            FaultKind::NamedEncoding => &mut self.named_encoding,
            FaultKind::Collision => &mut self.collision,
            FaultKind::Payload => &mut self.payload,
        }
    }

    pub(crate) fn add(&mut self, kind: FaultKind, key: FaultKey, e: ExportError) {
        keep_least(self.slot(kind), key, e);
    }

    /// A collision of `line`.
    pub(crate) fn add_collision(&mut self, line: String) {
        self.add(
            FaultKind::Collision,
            FaultKey::of_line(&line),
            ExportError::Collision { line },
        );
    }

    pub(crate) fn merge(&mut self, other: FaultSet) {
        for (kind, f) in [
            (FaultKind::Encoding, other.encoding),
            (FaultKind::NamedEncoding, other.named_encoding),
            (FaultKind::Collision, other.collision),
            (FaultKind::Payload, other.payload),
        ] {
            if let Some((k, e)) = f {
                self.add(kind, k, e);
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.encoding.is_none()
            && self.named_encoding.is_none()
            && self.collision.is_none()
            && self.payload.is_none()
    }

    /// The fault the export reports. The kinds, highest first:
    /// - `--stream`: an encoding fault in a line that reads no thread's name, a collision, an
    ///   encoding fault in a line that reads one, a payload fault;
    /// - in memory: an encoding fault (either), a payload fault, a collision.
    ///
    /// Within the kind (in memory, within both encoding kinds together), the least key.
    pub(crate) fn resolve(self, stream: bool) -> Option<ExportError> {
        let FaultSet {
            encoding,
            named_encoding,
            collision,
            payload,
        } = self;
        let order = if stream {
            vec![encoding, collision, named_encoding, payload]
        } else {
            let mut enc = encoding;
            if let Some((k, e)) = named_encoding {
                keep_least(&mut enc, k, e);
            }
            vec![enc, payload, collision]
        };
        order.into_iter().flatten().next().map(|(_, e)| e)
    }
}

/// [`line_of`], except that every value is encoded and, if any fails, the failure with the least
/// [`FaultKey`] is returned (with `line_of`, the first in the line's order); boxed, as it is large.
pub(crate) fn line_of_keyed(
    sig: &Sig,
    ord: &OrdCounts,
    names: &[String],
    enc: &dyn Fn(&Val) -> Result<String, ExportError>,
) -> Result<String, Box<(FaultKey, ExportError)>> {
    let mut least: Option<(FaultKey, ExportError)> = None;
    let mut statuses = Vec::with_capacity(names.len());
    let mut words = Vec::with_capacity(names.len());
    for n in names {
        statuses.push(
            sig.status(n)
                .expect("conformance: a summary has a status per declared name"),
        );
        let mut w = Vec::with_capacity(sig.word(n).len());
        for o in sig.word(n) {
            let v = match o {
                Obs::Send(v) | Obs::Recv(Some(v)) => v,
                Obs::Recv(None) => {
                    w.push(ObsText::Recv(None));
                    continue;
                }
            };
            match enc(v) {
                Ok(t) => w.push(match o {
                    Obs::Send(_) => ObsText::Send(t),
                    _ => ObsText::Recv(Some(t)),
                }),
                Err(e) => keep_least(&mut least, FaultKey::of_value(v, &e, n), e),
            }
        }
        words.push(w);
    }
    if let Some(f) = least {
        return Err(Box::new(f));
    }
    let counts: Vec<u32> = match ord {
        OrdCounts::U8(c) => c.iter().map(|&x| u32::from(x)).collect(),
        OrdCounts::U16(c) => c.iter().map(|&x| u32::from(x)).collect(),
        OrdCounts::U32(c) => c.clone(),
    };
    Ok(render_line(names, &statuses, &words, &counts))
}

/// Whether encoding with `f` read a thread's name (the flag `--stream` defers a line by).
pub(crate) fn reads_thread_name<T>(f: impl FnOnce() -> T) -> (T, bool) {
    THREAD_TOUCHED.with(|t| t.set(false));
    let r = f();
    (r, THREAD_TOUCHED.with(|t| t.get()))
}

/// `G1`: a value's canonical bytes from its derived `Debug` rendering (G1-1);
/// refused with the value's type and the offending text.
pub(crate) fn encode_generic(v: &Val, threads: &ThreadNames) -> Result<String, ExportError> {
    encode_declared(v, threads, None)
}

pub(crate) fn encode_declared(
    v: &Val, threads: &ThreadNames, context: Option<(&ExecutionGraph, &[String])>,
) -> Result<String, ExportError> {
    encode_with(v, threads, context, false)
}

/// The text witness's encoding of a send (`execution_witness`): as
/// [`encode_generic`], except that a `{}` the message type does not declare is
/// written as an empty set, as before shapes existed. The witness prints every
/// send, invisible ones included, whose values are never summarised or
/// compared; a visible value's `{}` has already been checked strictly when its
/// summary line was encoded. A declared map is still refused.
pub(crate) fn encode_witness_value(v: &Val, threads: &ThreadNames) -> Result<String, ExportError> {
    encode_with(v, threads, None, true)
}

fn encode_with(
    v: &Val, threads: &ThreadNames, context: Option<(&ExecutionGraph, &[String])>,
    undeclared_as_set: bool,
) -> Result<String, ExportError> {
    let text = format!("{:?}", &*v.val);
    let parsed = parse_dbg(&text);
    let mut out = String::new();
    let rendered = parsed.and_then(|x| {
        render_dbg(&x, threads, &mut out)?;
        if has_empty_brace(&x) {
            let id = std::any::Any::type_id(v.val.msg_as_any_ref());
            check_braces(&x, &crate::conformance::shape::declared(id), undeclared_as_set)?;
        }
        if let Some((g, roles)) = context {
            check_payload(&x, g, roles)?;
        }
        Ok(())
    });
    match rendered {
        Ok(()) => Ok(out),
        Err(DbgError::Unparsed(at)) => Err(ExportError::Unparsed {
            type_name: v.type_name.clone(),
            rendering: text,
            at,
        }),
        Err(DbgError::Refused(what)) => Err(ExportError::Refused {
            type_name: v.type_name.clone(),
            rendering: text,
            what: what.to_string(),
        }),
        Err(DbgError::PayloadThread(reason)) => Err(ExportError::PayloadThread {
            type_name: v.type_name.clone(),
            reason,
        }),
        Err(DbgError::Thread(reason)) => Err(ExportError::Thread {
            type_name: v.type_name.clone(),
            reason,
        }),
    }
}

// ------------------------------------------------------- the line, shared --

/// One observation as text: a send, or a receive of a value or of ⊥ (`None`).
#[derive(Clone, Debug)]
enum ObsText {
    Send(String),
    Recv(Option<String>),
}

fn status_name(s: Status) -> &'static str {
    match s {
        Status::Done => "done",
        Status::Blocked => "blocked",
        Status::Errored => "err",
    }
}

fn status_of(name: &str) -> Option<Status> {
    match name {
        "done" => Some(Status::Done),
        "blocked" => Some(Status::Blocked),
        "err" => Some(Status::Errored),
        _ => None,
    }
}

/// A summary line in the normal form both sides share (X2, R2): `statuses`,
/// then `words`, then `counts`; the names in sorted order; no `n`; no
/// whitespace. `statuses` and `words` are aligned with `names`.
fn render_line(
    names: &[String],
    statuses: &[Status],
    words: &[Vec<ObsText>],
    counts: &[u32],
) -> String {
    let mut out = String::from("{\"statuses\":{");
    for (i, (n, s)) in names.iter().zip(statuses).enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}:\"{}\"", json_string(n), status_name(*s));
    }
    out.push_str("},\"words\":{");
    for (i, (n, w)) in names.iter().zip(words).enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}:[", json_string(n));
        for (j, o) in w.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            match o {
                ObsText::Send(v) => {
                    let _ = write!(out, "{{\"s\":{v}}}");
                }
                ObsText::Recv(Some(v)) => {
                    let _ = write!(out, "{{\"r\":{v}}}");
                }
                ObsText::Recv(None) => out.push_str("{\"r\":null}"),
            }
        }
        out.push(']');
    }
    out.push_str("},\"counts\":[");
    for (i, c) in counts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{c}");
    }
    out.push_str("]}");
    out
}

/// The declared names, sorted (byte order, as `OrdCounts::of`) and deduplicated.
pub(crate) fn sorted_names(visible: &[String]) -> Vec<String> {
    let mut names = visible.to_vec();
    names.sort_unstable();
    names.dedup();
    names
}

/// Export/online declarations; in-process conformance keeps its own name rules.
pub(crate) fn checked_names(visible: &[String]) -> Result<Vec<String>, ExportError> {
    for n in visible {
        if n.is_empty() || n == "main" || n.starts_with('~') || !n.is_ascii() {
            return Err(ExportError::Names(format!("invalid declared visible name: {n:?}")));
        }
    }
    let names = sorted_names(visible);
    if names.len() != visible.len() {
        return Err(ExportError::Names("a visible name is declared twice".to_string()));
    }
    Ok(names)
}

/// The union is independent of which identities an execution happens to send.
pub(crate) fn declared_roles(
    visible: &[String], payload: &[String],
) -> Result<Vec<String>, ExportError> {
    let mut roles = checked_names(visible)?;
    let extra = checked_names(payload)?;
    for name in extra {
        if roles.contains(&name) {
            return Err(ExportError::Names(format!("role is declared twice: {name:?}")));
        }
        roles.push(name);
    }
    roles.sort_unstable();
    Ok(roles)
}

fn check_named_graph(
    g: &ExecutionGraph,
    visible: &[String],
    kind: &str,
) -> Result<(), ExportError> {
    for tid in g.thread_ids() {
        if g.is_thread_daemon(tid) {
            if let Some(n) = g.thread_name(tid) {
                if visible.iter().any(|v| v == n) {
                    return Err(ExportError::Names(format!(
                        "declared {kind} name is a daemon: {n:?}"
                    )));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn check_roles_graph(
    g: &ExecutionGraph, visible: &[String], roles: &[String],
) -> Result<(), ExportError> {
    check_named_graph(g, visible, "visible")?;
    check_named_graph(g, roles, "payload-nameable")
}

// --------------------------------------------------------------- exporter --

/// The header fields the caller names (X3): `program` and `size`, printed by
/// the join and never compared.
#[derive(Clone, Debug)]
pub struct ExportHeader {
    pub program: String,
    pub size: String,
}

/// What an export wrote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportStats {
    /// The summary lines written (the header not counted).
    pub lines: usize,
    /// The distinct summaries held: the index's orders, which `lines` equals
    /// (X1); on the partitioned path, where the line is the identity, the lines.
    pub orders_held: usize,
    /// The specification's explored graphs.
    pub spec_graphs: usize,
    /// `B` (MEAS-1 K2): the run's executions, its phases in milliseconds
    /// (`explore_ms` = the run's wall − `summarise_ms`; `export_ms` = encode +
    /// write), the completion classes and the shape counters.
    pub(crate) executions: usize,
    pub(crate) explore_ms: u128,
    pub(crate) summarise_ms: u128,
    pub(crate) export_ms: u128,
    pub(crate) graphs_complete: usize,
    pub(crate) graphs_blocked: usize,
    pub(crate) shape: crate::conformance::measure::Shape,
    /// P5 amendment 1 (B9), `--assertions-as-err`: the executions that had a failed assertion in a
    /// thread other than main (summarised with status `err` where the thread is visible). 0
    /// without the option, which refuses such a run instead.
    pub assertions: usize,
}

/// `B`'s test seams for [`export_with`] (MEAS-2); inert outside tests.
#[derive(Clone, Copy, Default)]
pub(crate) struct ExportSeams {
    /// Sleep this long inside the export phase (encode + write).
    #[cfg(test)]
    pub(crate) export_delay: Option<std::time::Duration>,
    /// `--stream`: the spill's chunk size in bytes (default `line_spill::CHUNK_BYTES`).
    #[cfg(test)]
    pub(crate) chunk_bytes: Option<usize>,
}

/// `B`'s test seams for [`conf_join_with`] (MEAS-2); inert outside tests.
#[derive(Clone, Copy, Default)]
pub(crate) struct JoinSeams {
    /// Sleep this long inside the index phase.
    #[cfg(test)]
    pub(crate) index_delay: Option<std::time::Duration>,
    /// Sleep this long inside the lookup phase.
    #[cfg(test)]
    pub(crate) lookup_delay: Option<std::time::Duration>,
}

/// Why an export was refused; no file is written (X4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportError {
    Threshold(crate::ThresholdStop),
    /// The configuration's index is not `Set`.
    NotSet,
    /// The configuration's `ConsType` has no format `model` (G1-4).
    Model(String),
    /// An invalid export/online declaration.
    Names(String),
    /// A value's `Debug` rendering outside the derived grammar (G1-1).
    Unparsed {
        type_name: String,
        rendering: String,
        at: usize,
    },
    /// A value holding a form the format refuses (G1-1), named.
    Refused {
        type_name: String,
        rendering: String,
        what: String,
    },
    /// An unnamed, unknown or genuinely conflicting `ThreadId` in the run (G1-1).
    Thread { type_name: String, reason: String },
    /// A daemon or undeclared identity in a visible payload.
    PayloadThread { type_name: String, reason: String },
    /// Two entries rendering one line: their `Debug` and `PartialEq` disagree (P3).
    Collision { line: String },
    /// The specification run did not exhaust.
    NotExhausted(String),
    /// The program raised assertions (the format's specification side raises none).
    SpecErrors(usize),
    /// Writing the file failed.
    Io(String),
}

/// `G1-4`: the format's `model` of a `ConsType`: FIFO → `p2p`, Bag → `asyn`,
/// Causal (and the deprecated CD) → `cd`; the others have none.
#[allow(deprecated)]
pub fn model_name(c: ConsType) -> Result<&'static str, ExportError> {
    match c {
        ConsType::FIFO => Ok("p2p"),
        ConsType::Bag => Ok("asyn"),
        ConsType::Causal | ConsType::CD => Ok("cd"),
        other => Err(ExportError::Model(format!("{other:?}"))),
    }
}

pub(crate) fn header_line(
    h: &ExportHeader, names: &[String], roles: &[String], model: &str,
) -> String {
    header_line_enumerated(h, names, roles, model, Enumeration::Complete)
}

/// [`header_line`] with the file's `enumeration`: `bounded` for `export --only-blocked`.
pub(crate) fn header_line_enumerated(
    h: &ExportHeader,
    names: &[String],
    roles: &[String],
    model: &str,
    enumeration: Enumeration,
) -> String {
    let visible: Vec<String> = names.iter().map(|n| json_string(n)).collect();
    let roles: Vec<String> = roles.iter().map(|n| json_string(n)).collect();
    format!(
        "{{\"format\":1,\"minor\":1,\"tool\":\"traceforge\",\"program\":{},\
         \"size\":{},\"visible\":[{}],\
         \"roles\":[{}],\"model\":{},\"enumeration\":{},\"encoding\":1}}",
        json_string(&h.program),
        json_string(&h.size),
        visible.join(","),
        roles.join(","),
        json_string(model),
        json_string(enumeration.name())
    )
}

/// The line of one entry of the specification's index (X2), its values encoded
/// by `enc`.
pub(crate) fn line_of(
    sig: &Sig,
    ord: &OrdCounts,
    names: &[String],
    enc: &dyn Fn(&Val) -> Result<String, ExportError>,
) -> Result<String, ExportError> {
    let mut statuses = Vec::with_capacity(names.len());
    let mut words = Vec::with_capacity(names.len());
    for n in names {
        statuses.push(
            sig.status(n)
                .expect("conformance: a summary has a status per declared name"),
        );
        let mut w = Vec::with_capacity(sig.word(n).len());
        for o in sig.word(n) {
            w.push(match o {
                Obs::Send(v) => ObsText::Send(enc(v)?),
                Obs::Recv(Some(v)) => ObsText::Recv(Some(enc(v)?)),
                Obs::Recv(None) => ObsText::Recv(None),
            });
        }
        words.push(w);
    }
    let counts: Vec<u32> = match ord {
        OrdCounts::U8(c) => c.iter().map(|&x| u32::from(x)).collect(),
        OrdCounts::U16(c) => c.iter().map(|&x| u32::from(x)).collect(),
        OrdCounts::U32(c) => c.clone(),
    };
    Ok(render_line(names, &statuses, &words, &counts))
}

/// X4: the text goes to `<path>.tmp`, which is renamed into place, so the path
/// holds its earlier content or the whole export, and no `.tmp` stays behind.
/// A path ending in `.gz` is written gzip-compressed (`N2`, `summary_io.rs`).
pub(crate) fn write_replacing(path: &Path, text: &str) -> Result<(), ExportError> {
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(".tmp");
    let tmp = PathBuf::from(tmp);
    let written = summary_io::SummaryWriter::create(&tmp, summary_io::gz_by_name(path))
        .and_then(|mut f| {
            f.write_all(text.as_bytes())?;
            f.finish()
        })
        .and_then(|()| fs::rename(&tmp, path));
    written.map_err(|e| {
        let _ = fs::remove_file(&tmp);
        ExportError::Io(format!("{}: {e}", path.display()))
    })
}

/// `G1`: the export (G1-3). `program` is enumerated once as a specification
/// under `cc` (whose index must be `Set`) with this function's own completion
/// sink, which fills a `SetIndex` exactly as the stateful engine's specification
/// sink does (the same configuration with no bound, the same visible names,
/// `CompactSummary::at_completion` inserted at every completion) and records the
/// thread names. After the run every entry is encoded by its values' derived
/// `Debug` rendering and the file is written: the header, then one line per
/// entry in byte order. Every refusal comes before the write.
pub fn export<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
) -> Result<ExportStats, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_with(cc, program, header, path, ExportSeams::default())
}

/// [`export`] with `B`'s test seams.
pub(crate) fn export_with<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
    seams: ExportSeams,
) -> Result<ExportStats, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_with_store(cc, program, header, path, seams, None, false, false).0
}

/// [`export_with`] that also writes a graph store (`--graphs`) when `store` is given: one graph
/// per distinct line, from the line's first execution, written after the export succeeded. The
/// second result is `None` without a store, else the store's report or its write error.
///
/// `stream` (`export --stream`): lines are written to disk as they are produced and merged
/// in byte order at the end ([`super::line_spill`]); per distinct line two 128-bit hashes (the
/// line's and its signature shape's, in a hash table) stay in memory, with the summaries of the
/// lines whose encoding reads a thread's name (rendered at the end) and the chunk buffer. The file
/// is the in-memory export's, except: two unequal summaries of one shape that render alike are
/// not refused (as `export --threads N`); the first encoding error met is reported, which need
/// not be the first in byte order. Not with a graph store.
///
/// `only_blocked` (`export --only-blocked`): a completion that is not blocked is counted
/// (`graphs_complete`) and dropped before it is summarised, so the file holds the lines of the
/// blocked executions only. The exploration is unchanged; such a file is a diagnostic, not a
/// specification: its header says `enumeration: bounded` (the rest of the header is the full
/// export's), so a join refuses it as a specification (pairing C4). The payload checks and the
/// encoding apply to the blocked executions only, so a run whose full export is refused for a
/// value only a completed execution holds is not refused here. With a graph store (`--graphs`)
/// the store is built from the same filtered stream: one graph per blocked line,
/// the first execution of each (subject to `--graphs-limit` and the store's own refusals, which
/// are reported without failing the export); completed executions are never stored.
#[allow(clippy::type_complexity)]
pub(crate) fn export_with_store<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
    seams: ExportSeams,
    store: Option<crate::conformance::witness_graph::GraphStoreOpts>,
    only_blocked: bool,
    stream: bool,
) -> (
    Result<ExportStats, ExportError>,
    Option<Result<crate::conformance::witness_graph::StoreReport, String>>,
)
where
    P: Fn() + Send + Sync + 'static,
{
    let wanted = store.is_some();
    let store = Rc::new(RefCell::new(store.map(|o| {
        crate::conformance::witness_graph::StoreBuilder::new(o, &cc.visible)
    })));
    let r = export_inner(
        cc,
        program,
        header,
        path,
        seams,
        &store,
        only_blocked,
        stream,
    );
    let report = match (&r, wanted) {
        (_, false) => None,
        (Err(_), true) => None,
        (Ok((_, text, sorted)), true) => {
            let b = store.borrow_mut().take().expect("conformance: the store builder is kept");
            Some(b.finish(text, sorted))
        }
    };
    (r.map(|(stats, _, _)| stats), report)
}

/// P5 amendment 1 (B9): whether an execution's graph has a failed assertion (`Block(Assert)`)
/// in a thread other than main, and in main. Every index is scanned, as `status_of` does, so a
/// later block cannot hide the assertion.
pub(crate) fn assert_threads(g: &ExecutionGraph) -> (bool, bool) {
    use crate::event::Event;
    use crate::event_label::{BlockType, LabelEnum};
    let main = crate::thread::main_thread_id();
    let (mut other, mut in_main) = (false, false);
    for t in g.thread_ids() {
        let failed = (0..g.thread_size(t) as u32).any(|i| {
            matches!(g.label(Event::new(t, i)), LabelEnum::Block(b) if matches!(b.btype(), BlockType::Assert))
        });
        if failed {
            if t == main {
                in_main = true;
            } else {
                other = true;
            }
        }
    }
    (other, in_main)
}

/// Completions between two export progress lines.
pub(crate) const EXPORT_PROGRESS_EVERY: usize = 1_000_000;

/// The export progress interval for the engine's progress setting: none (0) when progress is
/// off (`usize::MAX`), [`EXPORT_PROGRESS_EVERY`] at the default (0), else every `n`.
pub(crate) fn export_progress_interval(progress_report: usize) -> usize {
    match progress_report {
        usize::MAX => 0,
        0 => EXPORT_PROGRESS_EVERY,
        n => n,
    }
}

/// Every `every` completions (the engine's progress interval when one is set,
/// else [`EXPORT_PROGRESS_EVERY`]; none when progress is off), the sequential export prints
/// to stderr how many distinct lines it holds so far, so the file's (and, with `--stream`, the
/// chunks') size can be projected while it runs. `--stream`: the spill's distinct lines plus the
/// lines deferred to the end (they read a thread's name), and the spilled lines' bytes
/// (uncompressed, newline included; the deferred lines' bytes are not known before the end).
/// In memory: the index's summaries (lines are rendered at the end; no byte count).
fn export_progress(
    every: usize,
    completions: usize,
    index: &SetIndex,
    spill: Option<&super::line_spill::LineSpill>,
    line_bytes: u64,
) {
    if every == 0 || completions == 0 || !completions.is_multiple_of(every) {
        return;
    }
    match spill {
        Some(sp) => eprintln!(
            "export: {completions} completions, {} distinct lines ({} deferred), {line_bytes} line bytes spilled",
            sp.lines() + index.len(),
            index.len()
        ),
        None => eprintln!("export: {completions} completions, {} distinct summaries", index.len()),
    }
}

#[allow(clippy::type_complexity)]
fn export_inner<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
    seams: ExportSeams,
    store: &Rc<RefCell<Option<crate::conformance::witness_graph::StoreBuilder>>>,
    only_blocked: bool,
    stream: bool,
) -> Result<(ExportStats, String, Vec<String>), ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    use crate::conformance::compact::Inserted;
    use crate::conformance::measure::Shape;
    use std::time::{Duration, Instant};
    let _ = &seams;
    if cc.index != IndexKind::Set {
        return Err(ExportError::NotSet);
    }
    let model = model_name(cc.config.cons_type)?;
    let names = checked_names(&cc.visible)?;
    let roles = declared_roles(&names, &cc.payload_names)?;
    let program: Arc<dyn Fn() + Send + Sync> = Arc::new(program);
    let mut config = cc.config.clone();
    config.max_iterations = None;
    let state = Rc::new(RefCell::new((SetIndex::new(), ThreadNames::new(), 0usize)));
    // `B` (MEAS-1 K2): the summarise phase, the completion classes, the shape.
    let probe = Rc::new(RefCell::new((
        Duration::ZERO,
        0usize,
        0usize,
        Shape::default(),
    )));
    let refusal = Rc::new(RefCell::new(None));
    // Every encoding, collision and payload fault of the run, the least per kind;
    // reported after the run by the mode's precedence (`FaultSet::resolve`).
    let faults: Rc<RefCell<FaultSet>> = Rc::new(RefCell::new(FaultSet::default()));
    if stream && store.borrow().is_some() {
        return Err(ExportError::Io(
            "--stream does not write a graph store".to_owned(),
        ));
    }
    // `--stream`: the spill.
    let spill = Rc::new(RefCell::new(if stream {
        #[cfg(test)]
        let chunk_bytes = seams.chunk_bytes.unwrap_or(super::line_spill::CHUNK_BYTES);
        #[cfg(not(test))]
        let chunk_bytes = super::line_spill::CHUNK_BYTES;
        Some(
            super::line_spill::LineSpill::new(path, chunk_bytes)
                .map_err(|e| ExportError::Io(format!("{}: {e}", path.display())))?,
        )
    } else {
        None
    }));
    let path_text = path.display().to_string();
    // B9: (executions with a failed assertion outside main only, executions with one in main).
    let asserts = Rc::new(std::cell::Cell::new((0usize, 0usize)));

    // The streamed lines' bytes so far, for the progress line.
    let line_bytes = Rc::new(std::cell::Cell::new(0u64));
    let progress_every = export_progress_interval(cc.config.progress_report);
    let sink: CompletionSink = {
        let refusal = Rc::clone(&refusal);
        let faults = Rc::clone(&faults);
        let spill = Rc::clone(&spill);
        let asserts = Rc::clone(&asserts);

        let line_bytes = Rc::clone(&line_bytes);
        let state = Rc::clone(&state);
        let probe = Rc::clone(&probe);
        let audit = cc.config.graph_audit.clone();
        let visible = cc.visible.clone();
        let names = names.clone();
        let roles = roles.clone();
        let store = Rc::clone(store);
        Box::new(move |g: &ExecutionGraph, _: &MustState| {
            if let Err(e) = check_roles_graph(g, &visible, &roles) {
                *refusal.borrow_mut() = Some(e);
                return SinkVerdict::Stop;
            }
            let (events, messages) = Shape::graph_counts(g);
            let blocked = g.check_blocked().is_some();
            // B9: count the executions with a failed assertion (refused below without the option).
            let (other, in_main) = assert_threads(g);
            if other || in_main {
                let (a, m) = asserts.get();
                asserts.set((a + usize::from(other && !in_main), m + usize::from(in_main)));
            }
            if only_blocked && !blocked {
                // Counted as a completion, never summarised, indexed or stored.
                let mut st = state.borrow_mut();
                st.2 += 1;
                export_progress(
                    progress_every,
                    st.2,
                    &st.0,
                    spill.borrow().as_ref(),
                    line_bytes.get(),
                );
                drop(st);
                let mut pr = probe.borrow_mut();
                pr.1 += 1;
                pr.3.add_graph_counts(events, messages);
                super::graph_audit::record(&audit, g, &visible);
                return SinkVerdict::Continue;
            }
            let t = Instant::now();
            let s = CompactSummary::at_completion(g, &visible, "specification");
            super::diag::at_completion(g, &visible, None);
            let mut st = state.borrow_mut();
            let streaming = spill.borrow().is_some();
            // Without `--stream` the lines are rendered at the end,
            // without this execution, so its payloads are checked now.
            if !streaming {
                if let Some((k, e)) = payload_fault(&s.sig, g, &visible, &roles) {
                    faults.borrow_mut().add(FaultKind::Payload, k, e);
                }
            }
            let new = if let Some(sp) = spill.borrow_mut().as_mut() {
                // `--stream`: the graph's own names first, then the line; a line that reads a
                // thread's name goes to the index and is rendered at the end.
                record_thread_names(g, &mut st.1);
                // The line encoded with this execution's payload check.
                // An `Ok` line equals the unchecked encoding (the check only refuses) and says that
                // every payload passed. On any error the payload faults are collected and the
                // line is encoded unchecked, every value of it (its least fault).
                let (mut r, mut touched) = reads_thread_name(|| {
                    line_of_keyed(&s.sig, &s.ord, &names, &|v| {
                        encode_declared(v, &st.1, Some((g, &roles)))
                    })
                });
                if r.is_err() {
                    if let Some((k, e)) = payload_fault(&s.sig, g, &visible, &roles) {
                        faults.borrow_mut().add(FaultKind::Payload, k, e);
                    }
                    (r, touched) = reads_thread_name(|| {
                        line_of_keyed(&s.sig, &s.ord, &names, &|v| encode_generic(v, &st.1))
                    });
                }
                if touched {
                    st.0.insert(&s);
                } else {
                    match r {
                        Ok(line) => {
                            let len = line.len();
                            match sp.add(line.clone(), s.hash) {
                                Ok(super::line_spill::Added::New) => {
                                    line_bytes.set(line_bytes.get() + len as u64 + 1);
                                    probe.borrow_mut().3.add_summary_bytes(len)
                                }
                                Ok(super::line_spill::Added::Seen) => {}
                                Ok(super::line_spill::Added::Collision) => {
                                    faults.borrow_mut().add_collision(line);
                                }
                                Err(e) => {
                                    *refusal.borrow_mut() =
                                        Some(ExportError::Io(format!("{}: {e}", path_text)));
                                    return SinkVerdict::Stop;
                                }
                            }
                        }
                        Err(f) => {
                            let (k, e) = *f;
                            faults.borrow_mut().add(FaultKind::Encoding, k, e);
                        }
                    }
                }
                false
            } else {
                let new = matches!(st.0.insert(&s).1, Inserted::Stored(_));
                record_thread_names(g, &mut st.1);
                new
            };
            st.2 += 1;
            export_progress(
                progress_every,
                st.2,
                &st.0,
                spill.borrow().as_ref(),
                line_bytes.get(),
            );
            // `--graphs`: the first execution of a new line, while the limit allows. Its time is
            // the store's, kept out of the summarise phase here and out of exploration below.
            let mut graph_time = Duration::ZERO;
            if new {
                if let Some(b) = store.borrow_mut().as_mut().filter(|b| b.wants()) {
                    let tg = Instant::now();
                    // A line that does not encode is refused by the export itself, later.
                    if let Ok(line) = line_of(&s.sig, &s.ord, &names, &|v| encode_generic(v, &st.1)) {
                        b.add(g, line, st.2);
                    }
                    graph_time = tg.elapsed();
                    b.time_line(graph_time);
                }
            }
            let mut pr = probe.borrow_mut();
            // Word lengths need no encoding; payload names are resolved after enumeration.
            pr.3.add_summary(&s, &names, 0);
            pr.0 += t.elapsed().saturating_sub(graph_time);
            if blocked {
                pr.2 += 1;
            } else {
                pr.1 += 1;
            }
            pr.3.add_graph_counts(events, messages);
            super::graph_audit::record(&audit, g, &visible);
            SinkVerdict::Continue
        })
    };
    let run_started = Instant::now();
    let run = stateful::enumerate(
        stateful::EnumRun {
            config,
            visible: cc.visible.clone(),
            mode: ConfMode::Enumerate,
            sink,
            cut: false,
            stop_at_first_report: false,
            gate_sink: None,
            paper_events: false,
        },
        &program,
    );
    // The graphs' walk and encoding are not exploration.
    let run_wall = run_started
        .elapsed()
        .saturating_sub(store.borrow().as_ref().map_or(Duration::ZERO, |b| b.time));
    if let Some(e) = refusal.borrow_mut().take() {
        return Err(e);
    }
    let errors = run.visible_errors.len()
        + run
            .diagnostics
            .iter()
            .filter(|d| d.reason == DiagnosticReason::InvisibleThread)
            .count();
    if let SearchEnd::Threshold(reason) = run.end.clone() {
        return Err(ExportError::Threshold(reason));
    }
    // B9: under `--assertions-as-err` only a failed assertion in main refuses the run (today's
    // rule); without the option every one does.
    if errors > 0 && (!cc.config.assertions_as_err || asserts.get().1 > 0) {
        return Err(ExportError::SpecErrors(errors));
    }
    if run.end != SearchEnd::StateSpaceExhausted {
        return Err(ExportError::NotExhausted(format!("{:?}", run.end)));
    }
    let st = state.borrow();
    let (index, threads, graphs) = (&st.0, &st.1, st.2);
    let (summarise, complete, blocked, mut shape) = probe.borrow().clone();
    let export_started = Instant::now();
    let text = if only_blocked {
        header_line_enumerated(header, &names, &roles, model, Enumeration::Bounded)
    } else {
        header_line(header, &names, &roles, model)
    };
    if let Some(sp) = spill.borrow_mut().take() {
        // `--stream`: the deferred lines (those reading a thread's name), rendered with the
        // run's names; then the run's least fault by the stream's precedence; the merge.
        let mut sp = sp;
        let mut faults = std::mem::take(&mut *faults.borrow_mut());
        for (_, sig, _, ord) in index.entries() {
            let line = match line_of_keyed(sig, ord, &names, &|v| encode_generic(v, threads)) {
                Ok(line) => line,
                Err(f) => {
                    let (k, e) = *f;
                    faults.add(FaultKind::NamedEncoding, k, e);
                    continue;
                }
            };
            let len = line.len();
            match sp.add(line.clone(), sig.hash128()) {
                Ok(super::line_spill::Added::New) => shape.add_summary_bytes(len),
                Ok(super::line_spill::Added::Seen) => {}
                Ok(super::line_spill::Added::Collision) => faults.add_collision(line),
                Err(e) => return Err(ExportError::Io(format!("{}: {e}", path.display()))),
            }
        }
        if let Some(e) = faults.resolve(true) {
            return Err(e);
        }
        #[cfg(test)]
        if let Some(d) = seams.export_delay {
            std::thread::sleep(d);
        }
        let lines = sp.finish(path, &text).map_err(ExportError::Io)?;
        let export_ms = export_started.elapsed().as_millis();
        let stats = ExportStats {
            lines,
            orders_held: lines,
            spec_graphs: graphs,
            executions: run.executions,
            explore_ms: run_wall.saturating_sub(summarise).as_millis(),
            summarise_ms: summarise.as_millis(),
            export_ms,
            graphs_complete: complete,
            graphs_blocked: blocked,
            shape,
            assertions: asserts.get().0,
        };
        return Ok((stats, text, Vec::new()));
    }
    let mut sorted: Vec<String> = Vec::with_capacity(index.stats().entries);
    let mut faults = std::mem::take(&mut *faults.borrow_mut());
    for (_, sig, _, ord) in index.entries() {
        match line_of_keyed(sig, ord, &names, &|v| encode_generic(v, threads)) {
            Ok(line) => {
                shape.add_summary_bytes(line.len());
                sorted.push(line);
            }
            // Every line is rendered here, with the run's names: one encoding kind.
            Err(f) => {
                let (k, e) = *f;
                faults.add(FaultKind::Encoding, k, e);
            }
        }
    }
    // `SORTED-JOIN`: the lines in byte order, as `export --threads N` writes
    // them, so `conf-join --merge` can read either file as a sorted stream. Two
    // entries rendering one line (P3's collision) are adjacent after the sort,
    // so the refusal needs no set of the lines; the least such line is the first.
    sorted.sort_unstable();
    if let Some(w) = sorted.windows(2).find(|w| w[0] == w[1]) {
        faults.add_collision(w[0].clone());
    }
    // Encoding faults (conflicts learned late in the run included), then payload, then collision.
    if let Some(e) = faults.resolve(false) {
        return Err(e);
    }
    let lines = sorted.len();
    // The export seam sits just before the write, so a timer that stops before
    // the write would miss it (B's gate-3 finding).
    #[cfg(test)]
    if let Some(d) = seams.export_delay {
        std::thread::sleep(d);
    }
    let kept = if store.borrow().is_some() {
        crate::conformance::export_p::write_lines(path, &text, sorted.iter().cloned())?;
        sorted
    } else {
        crate::conformance::export_p::write_lines(path, &text, sorted.into_iter())?;
        Vec::new()
    };
    let export_ms = export_started.elapsed().as_millis();
    let stats = ExportStats {
        lines,
        orders_held: index.stats().entries,
        spec_graphs: graphs,
        executions: run.executions,
        explore_ms: run_wall.saturating_sub(summarise).as_millis(),
        summarise_ms: summarise.as_millis(),
        export_ms,
        graphs_complete: complete,
        graphs_blocked: blocked,
        shape,
        assertions: asserts.get().0,
    };
    Ok((stats, text, kept))
}

// ------------------------------------------------------ reader and join --

/// A decoded value: its canonical bytes. Equality is byte equality, the
/// format's comparison (J1); every decoded value has this one concrete type, so
/// equal decoded signatures share `Sig::hash128`. `Hash` is the string's, so it
/// agrees with `==`; `Sig::value_key` uses it (registered in `value_hashers`):
/// without it, signatures that differ only in values share one chain and every
/// insert compares the whole chain (conf-join's quadratic index, A2A E4).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct DecVal(pub(crate) String);

/// A file's `enumeration` (R1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Enumeration {
    Complete,
    Sampled,
    Bounded,
    Aborted,
}

impl Enumeration {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Enumeration::Complete => "complete",
            Enumeration::Sampled => "sampled",
            Enumeration::Bounded => "bounded",
            Enumeration::Aborted => "aborted",
        }
    }
}

/// A file's header as the join prints it (R1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FileHead {
    pub(crate) tool: String,
    pub(crate) program: String,
    pub(crate) size: String,
    pub(crate) model: String,
    pub(crate) visible: Vec<String>,
    pub(crate) roles: Option<Vec<String>>,
    pub(crate) enumeration: Enumeration,
}

/// Why an implementation line is not covered (J4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum MissClass {
    /// No specification line has the shape (kinds, lengths, statuses).
    NoBucket,
    /// The shape is held, not these values.
    NoSlot,
    /// The signature is held; no order of it is `≤` the line's.
    NotFound,
}

impl MissClass {
    pub(crate) fn name(self) -> &'static str {
        match self {
            MissClass::NoBucket => "no-bucket",
            MissClass::NoSlot => "no-slot",
            MissClass::NotFound => "not-found",
        }
    }
}

/// The join's verdict (J3-3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verdict {
    Conforms,
    Violation,
    /// A `sampled` implementation with every line covered.
    NoVerdict,
}

/// What `conf-join` found (J3-3).
#[derive(Clone, Debug)]
pub struct JoinReport {
    pub(crate) spec: FileHead,
    pub(crate) imp: FileHead,
    pub(crate) verdict: Verdict,
    /// The uncovered implementation lines, normalised, in the file's order.
    pub(crate) uncovered: Vec<(MissClass, String)>,
    /// `JOIN-TOTAL`: Σ `n` over the uncovered implementation lines (0 with
    /// none); `None` when one of them carries no `n` (TraceForge omits it).
    pub(crate) uncovered_total: Option<u128>,
    /// `B` (MEAS-1 K3): the specification's read + inserts, the `covers`
    /// loop, the whole call, in milliseconds; the two files' line counts; the
    /// shape counters over the implementation's lines. `CJ-MEM` (a): when the
    /// join is given the pairing check's reading (`conf_join_pre` with a
    /// `PreRead`), `index_ms` is the inserts only and `join_ms` holds neither
    /// file's read (both were read inside the pairing check, which `wall_ms`
    /// still includes).
    pub(crate) index_ms: u128,
    pub(crate) lookup_ms: u128,
    pub(crate) join_ms: u128,
    pub(crate) spec_lines: usize,
    pub(crate) impl_lines: usize,
    pub(crate) shape: crate::conformance::measure::Shape,
    /// `SORTED-JOIN`: the merge's counters (`None` for the in-memory join).
    pub(crate) merge: Option<MergeStats>,
    /// `DECIDE`: the post-pass's classifications (`None` without `--decide`).
    pub(crate) decide: Option<DecideReport>,
    /// `--witness-dir`: what became of each uncovered line's graph (`None` without it).
    pub(crate) witness: Option<crate::conformance::witness_join::WitnessSummary>,
}

/// `DECIDE`: one uncovered line's classification and its witness, rendered.
#[derive(Clone, Debug)]
pub(crate) struct DecideEntry {
    pub(crate) decision: crate::conformance::decide::Decision,
    /// For a violation: the labelled word (`<role>:<observation>` in the
    /// witness's order), then the statuses.
    pub(crate) witness: Option<String>,
    /// The specification lines of the effective group (`k_min` of them), in normal form: the
    /// candidate's statuses and words with each effective order's counts.
    pub(crate) nearest: Vec<String>,
}

/// `DECIDE`: the classifications of the uncovered lines, `entries` in the
/// order of `JoinReport::uncovered`, and the counters.
#[derive(Clone, Debug, Default)]
pub(crate) struct DecideReport {
    pub(crate) entries: Vec<DecideEntry>,
    pub(crate) violations: usize,
    pub(crate) false_alarms: usize,
    pub(crate) unresolved: usize,
    /// The largest `k` (specification orders of the candidate's signature).
    pub(crate) max_group: usize,
    /// Search states over all candidates.
    pub(crate) states: u64,
    pub(crate) budget: u64,
    pub(crate) ms: u128,
}

impl DecideReport {
    fn new(budget: u64) -> Self {
        DecideReport { budget, ..DecideReport::default() }
    }

    fn push(&mut self, e: DecideEntry) {
        use crate::conformance::decide::Outcome;
        match e.decision.outcome {
            Outcome::Violation(_) => self.violations += 1,
            Outcome::FalseAlarm => self.false_alarms += 1,
            Outcome::Unresolved => self.unresolved += 1,
        }
        self.max_group = self.max_group.max(e.decision.group);
        self.states += e.decision.states;
        self.entries.push(e);
    }
}

/// DECIDE: convert only orders in a signature group used by a miss.
fn ord_u16(o: &OrdCounts, path: &Path, line: usize) -> Result<Vec<u16>, JoinError> {
    match o {
        OrdCounts::U8(v) => Ok(v.iter().map(|c| u16::from(*c)).collect()),
        OrdCounts::U16(v) => Ok(v.clone()),
        OrdCounts::U32(v) => v.iter()
            .map(|&c| {
                u16::try_from(c).map_err(|_| JoinError(format!(
                    "decide: {}: line {line}: count {c} exceeds 65535", path.display()
                )))
            })
            .collect(),
    }
}

/// `DECIDE`: classifies the uncovered line `key` (a normal form over the
/// sorted `names`) against `group`, the count vectors of the specification's
/// lines of its signature (empty for `no-bucket` and `no-slot`).
fn decide_entry(
    key: &str,
    names: &[String],
    group: &[Vec<u16>],
    budget: u64,
) -> Result<DecideEntry, JoinError> {
    use crate::conformance::decide::{decide, Outcome};
    let bad = |what: &str| JoinError(format!("decide: a normal-form line: {what}: {key}"));
    let v: Value = serde_json::from_str(key).map_err(|_| bad("not JSON"))?;
    let (Some(Value::Object(sm)), Some(Value::Object(wm)), Some(Value::Array(cs))) =
        (v.get("statuses"), v.get("words"), v.get("counts"))
    else {
        return Err(bad("no statuses, words or counts"));
    };
    let mut statuses = Vec::with_capacity(names.len());
    let mut obs: Vec<Vec<String>> = Vec::with_capacity(names.len());
    for n in names {
        statuses.push(sm.get(n).and_then(Value::as_str).ok_or_else(|| bad("a status"))?);
        let Some(Value::Array(w)) = wm.get(n) else {
            return Err(bad("a word"));
        };
        let mut texts = Vec::with_capacity(w.len());
        for o in w {
            let Some((k, x)) = o.as_object().and_then(|m| m.iter().next()) else {
                return Err(bad("an observation"));
            };
            let x = if x.is_null() {
                "null".to_string()
            } else {
                normal_value(x).map_err(|e| bad(&e))?
            };
            texts.push(format!("{{{}:{x}}}", json_string(k)));
        }
        obs.push(texts);
    }
    let counts: Vec<u16> = cs
        .iter()
        .map(|c| {
            let c = c.as_u64().ok_or_else(|| bad("a count"))?;
            u16::try_from(c).map_err(|_| bad(&format!("count {c} exceeds 65535")))
        })
        .collect::<Result<_, _>>()?;
    let lens: Vec<usize> = obs.iter().map(Vec::len).collect();
    let decision = decide(&lens, &counts, group, budget);
    let witness = match &decision.outcome {
        Outcome::Violation(w) => {
            let mut out = String::new();
            for (j, &(t, i)) in w.iter().enumerate() {
                if j > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "{}:{}", names[t], obs[t][i]);
            }
            out.push_str(" ; statuses:");
            for (n, st) in names.iter().zip(&statuses) {
                let _ = write!(out, " {n}={st}");
            }
            Some(out)
        }
        Outcome::FalseAlarm | Outcome::Unresolved => None,
    };
    // The nearest specification lines: the same signature, the effective orders' counts. The
    // counts are the normal form's last key, and nothing after them holds a string.
    let at = key.rfind(",\"counts\":[").ok_or_else(|| bad("no counts"))?;
    let nearest = crate::conformance::decide::effective_group(&lens, &counts, group)
        .into_iter()
        .map(|j| {
            let c: Vec<String> = group[j].iter().map(u16::to_string).collect();
            format!("{},\"counts\":[{}]}}", &key[..at], c.join(","))
        })
        .collect();
    Ok(DecideEntry { decision, witness, nearest })
}

/// `SORTED-JOIN`: what the merge over two sorted files held at most.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MergeStats {
    /// Signature groups of the specification file.
    pub spec_groups: usize,
    /// The largest specification group's line count (the index held at most).
    pub max_group_lines: usize,
}

impl JoinReport {
    /// 0 for conforms or no verdict (partial or not), 1 for a violation.
    pub fn exit_code(&self) -> u8 {
        match self.verdict {
            Verdict::Violation => 1,
            Verdict::Conforms | Verdict::NoVerdict => 0,
        }
    }
}

/// Why `conf-join` refused its input (exit 2): the file, the line where one is
/// at fault, and what is wrong.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinError(pub(crate) String);

impl std::error::Error for JoinError {}

/// A value's normal form (R2, ruling Q8; G1-2 widened Q9): integers, strings,
/// booleans, lists and `{t, f}` objects; `Err` names a value version 1 forbids.
pub(crate) fn normal_value(v: &Value) -> Result<String, String> {
    normal_value_with(v, &mut |_, _| {})
}

/// [`normal_value`], calling `on_tag(t, |f|)` for every `{t, f}` object in
/// pre-order (an object before its fields, the fields in order). The calls of a
/// value that is refused stop at the refusal.
fn normal_value_with(v: &Value, on_tag: &mut dyn FnMut(&str, usize)) -> Result<String, String> {
    match v {
        Value::Number(n) => match n.as_i64() {
            Some(i) => Ok(i.to_string()),
            None => Err(invalid(
                "a number other than an integer within signed 64 bits",
            )),
        },
        Value::Object(m) => {
            let (Some(Value::String(tag)), Some(Value::Array(fields)), 2) =
                (m.get("t"), m.get("f"), m.len())
            else {
                return Err(invalid("an object other than {\"t\":…,\"f\":[…]}"));
            };
            on_tag(tag, fields.len());
            let mut out = format!("{{\"t\":{},\"f\":[", json_string(tag));
            for (i, x) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&normal_value_with(x, on_tag)?);
            }
            out.push_str("]}");
            Ok(out)
        }
        Value::Null => Err(invalid("`null` other than ⊥")),
        // `G1-2`: strings, booleans and lists, as JMC's reader (J3's Q9 superseded).
        Value::String(s) => Ok(json_string(s)),
        Value::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
        Value::Array(items) => {
            let mut out = String::from("[");
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&normal_value_with(x, on_tag)?);
            }
            out.push(']');
            Ok(out)
        }
    }
}

fn invalid(what: &str) -> String {
    format!("{what} is invalid in format version 1")
}

/// An object's keys, which must be exactly the declared names.
fn exact_keys(
    m: &serde_json::Map<String, Value>,
    names: &[String],
    what: &str,
) -> Result<(), String> {
    let mut keys: Vec<&str> = m.keys().map(String::as_str).collect();
    keys.sort_unstable();
    let want: Vec<&str> = names.iter().map(String::as_str).collect();
    if keys != want {
        return Err(format!(
            "`{what}` has the keys {keys:?}, not the visible names {want:?}"
        ));
    }
    Ok(())
}

/// One summary line (R2, R3): its normal form, which is also the duplicate
/// key, and its summary for the index. `names` are the header's, sorted.
pub(crate) fn parse_line(
    text: &str,
    names: &[String],
) -> Result<(String, CompactSummary), String> {
    parse_line_n(text, names).map(|(key, summary, _)| (key, summary))
}

/// [`parse_line`] and the line's `n` (`JOIN-TOTAL`): `Some` for an integer in
/// 1 ..= `i64::MAX`, `None` for no `n` or any other value. `n` is information
/// only: it is outside the normal form, and its value refuses the line only
/// outside the file's common domain ([`common_domain`]).
pub(crate) fn parse_line_n(
    text: &str,
    names: &[String],
) -> Result<(String, CompactSummary, Option<u64>), String> {
    parse_line_scan(text, names, &mut |_, _| {}, None)
}

/// [`parse_line_n`] for the pairing check (`ONE-PARSE`), which reads its C10,
/// C13 and C18 facts off this parse instead of parsing the line again:
/// `on_tag(t, |f|)` for every `{t, f}` object of the observations, words in
/// `names` order, observations in order, each value in pre-order; and, when
/// `lens` is given, it is cleared and receives each word's length in `names`
/// order. On `Err` the calls made so far are those of the line's prefix.
pub(crate) fn parse_line_scan(
    text: &str,
    names: &[String],
    on_tag: &mut dyn FnMut(&str, usize),
    mut lens: Option<&mut Vec<usize>>,
) -> Result<(String, CompactSummary, Option<u64>), String> {
    if let Some(l) = lens.as_deref_mut() {
        l.clear();
    }
    let v: Value = serde_json::from_str(text).map_err(|e| format!("not JSON: {e}"))?;
    let Value::Object(m) = v else {
        return Err("the line is not a JSON object".to_string());
    };
    let n = m.get("n").and_then(Value::as_i64).filter(|&n| n >= 1).map(|n| n as u64);
    if let Some(k) = m
        .keys()
        .find(|k| !matches!(k.as_str(), "statuses" | "words" | "counts" | "n"))
    {
        return Err(format!("unknown key `{k}`"));
    }
    let Some(Value::Object(sm)) = m.get("statuses") else {
        return Err("no `statuses` object".to_string());
    };
    let Some(Value::Object(wm)) = m.get("words") else {
        return Err("no `words` object".to_string());
    };
    let Some(Value::Array(cs)) = m.get("counts") else {
        return Err("no `counts` array".to_string());
    };
    exact_keys(sm, names, "statuses")?;
    exact_keys(wm, names, "words")?;

    let mut statuses = Vec::with_capacity(names.len());
    let mut words: Vec<Vec<ObsText>> = Vec::with_capacity(names.len());
    for n in names {
        let Value::String(s) = &sm[n] else {
            return Err(format!("the status of `{n}` is not a string"));
        };
        statuses.push(status_of(s).ok_or_else(|| format!("unknown status `{s}`"))?);
        let Value::Array(obs) = &wm[n] else {
            return Err(format!("the word of `{n}` is not an array"));
        };
        if obs.len() as u64 > u64::from(u32::MAX) {
            return Err(format!(
                "the visible thread `{n}` has {} visible events; counts support at most {}",
                obs.len(), u32::MAX
            ));
        }
        if let Some(l) = lens.as_deref_mut() {
            l.push(obs.len());
        }
        let mut w = Vec::with_capacity(obs.len());
        for o in obs {
            let one = match o {
                Value::Object(om) if om.len() == 1 => om.iter().next(),
                _ => None,
            };
            w.push(match one {
                Some((k, x)) if k == "s" && !x.is_null() => ObsText::Send(normal_value_with(x, on_tag)?),
                Some((k, Value::Null)) if k == "r" => ObsText::Recv(None),
                Some((k, x)) if k == "r" => ObsText::Recv(Some(normal_value_with(x, on_tag)?)),
                _ => {
                    return Err(format!(
                        "an observation of `{n}` is not {{\"s\":V}}, {{\"r\":V}} or {{\"r\":null}}"
                    ))
                }
            });
        }
        words.push(w);
    }

    // `counts` (R2): Σ_t |w_t| · (T − 1) entries, event-major, each bounded by
    // the other thread's word length.
    let t = names.len();
    let total: usize = words.iter().map(Vec::len).sum();
    let want = total * t.saturating_sub(1);
    if cs.len() != want {
        return Err(format!("`counts` has {} entries, not {want}", cs.len()));
    }
    let mut counts = Vec::with_capacity(want);
    let mut it = cs.iter();
    for (ti, w) in words.iter().enumerate() {
        for _ in w {
            for (tj, other) in words.iter().enumerate() {
                if tj == ti {
                    continue;
                }
                let c = it.next().expect("conformance: the length was checked");
                let c = c
                    .as_u64()
                    .ok_or_else(|| "a count is not a non-negative integer".to_string())?;
                if c > other.len() as u64 {
                    return Err(format!(
                        "a count {c} exceeds the length {} of `{}`'s word",
                        other.len(),
                        names[tj]
                    ));
                }
                counts.push(c as u32);
            }
        }
    }

    let key = render_line(names, &statuses, &words, &counts);
    writer_form(text, &key, m.get("n"))?;

    // The summary uses the longest word's width, as `OrdCounts::of`.
    let longest = words.iter().map(Vec::len).max().unwrap_or(0);
    let ord = if longest > u16::MAX as usize {
        OrdCounts::U32(counts)
    } else if longest > u8::MAX as usize {
        OrdCounts::U16(counts.into_iter().map(|c| c as u16).collect())
    } else {
        OrdCounts::U8(counts.into_iter().map(|c| c as u8).collect())
    };
    let mut sig_statuses = BTreeMap::new();
    let mut sig_words = BTreeMap::new();
    for ((n, s), w) in names.iter().zip(&statuses).zip(&words) {
        sig_statuses.insert(n.clone(), *s);
        let decoded: Vec<Obs> = w
            .iter()
            .map(|o| match o {
                ObsText::Send(v) => Obs::Send(Val::new(DecVal(v.clone()))),
                ObsText::Recv(Some(v)) => Obs::Recv(Some(Val::new(DecVal(v.clone())))),
                ObsText::Recv(None) => Obs::Recv(None),
            })
            .collect();
        sig_words.insert(n.clone(), decoded);
    }
    let sig = Sig::from_words(sig_statuses, sig_words);
    let summary = CompactSummary {
        hash: sig.hash128(),
        sig,
        sig_est: 32 * total + 16 * t,
        ord,
    };
    Ok((key, summary, n))
}

/// A summary line is accepted only in the form both writers emit: its normal
/// form, optionally followed by an `n` member (JMC's execution count) as the
/// last member, compact. This refuses what a writer never writes: a repeated
/// key, members or `t`/`f` out of order, whitespace, other spellings of a value.
/// The value of `n` is checked only as every value of the file is
/// ([`common_domain`]): `n` is information only, and one that is not a positive
/// integer empties the join's total without refusing the line. `key` is the
/// line's normal form, `n` its `n` member.
fn writer_form(text: &str, key: &str, n: Option<&Value>) -> Result<(), String> {
    let expected = match n {
        None => key.to_owned(),
        Some(v) => {
            // `n` is compared by its own text, compact: a number outside u64
            // (2^64, say) has no exact re-rendering.
            let head = format!("{},\"n\":", &key[..key.len() - 1]);
            if let Some(raw) = text.strip_prefix(&head).and_then(|r| r.strip_suffix('}')) {
                if compact_json(raw) && serde_json::from_str::<Value>(raw).is_ok() {
                    return common_domain(raw);
                }
            }
            format!("{head}{v}}}")
        }
    };
    if text == expected {
        return Ok(());
    }
    let at = text.bytes().zip(expected.bytes()).take_while(|(a, b)| a == b).count();
    Err(format!(
        "the line is not in the form the writers emit (the normal form, then `n` if any; \
         compact, each key once, in order): it differs at byte {at}"
    ))
}

/// The domain every value of a file shares with JMC's reader, checked on the
/// text of `raw`, a valid compact JSON value: each number an integer literal
/// (no fraction or exponent), not `-0`, within signed 64 bits; no object with a
/// repeated key. The parsed value cannot show these: a fraction and an integer
/// above `u64::MAX` both parse as floats, and a repeated key keeps its last
/// value. The messages are JMC's, a repeated key decoded between plain quotes.
fn common_domain(raw: &str) -> Result<(), String> {
    let bytes = raw.as_bytes();
    // One entry per open object (its keys so far) or array (`None`), and
    // whether the next string in the innermost object is a key.
    let mut open: Vec<Option<HashSet<String>>> = Vec::new();
    let mut key_next = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                let start = i;
                i += 1;
                while bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                if key_next {
                    let key: String = serde_json::from_str(&raw[start..=i])
                        .map_err(|e| format!("not JSON: {e}"))?;
                    if let Some(Some(keys)) = open.last_mut() {
                        if !keys.insert(key.clone()) {
                            return Err(format!("duplicate key \"{key}\" in an object"));
                        }
                    }
                    key_next = false;
                }
                i += 1;
            }
            b'{' => {
                open.push(Some(HashSet::new()));
                key_next = true;
                i += 1;
            }
            b'[' => {
                open.push(None);
                i += 1;
            }
            b'}' | b']' => {
                open.pop();
                i += 1;
            }
            b',' => {
                key_next = matches!(open.last(), Some(Some(_)));
                i += 1;
            }
            b'-' | b'0'..=b'9' => {
                let start = i;
                while i < bytes.len() && matches!(bytes[i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                    i += 1;
                }
                let lit = &raw[start..i];
                if lit.bytes().any(|b| matches!(b, b'.' | b'e' | b'E' | b'+')) {
                    return Err(format!(
                        "number {lit} is not an integer literal (the format refuses floating-point values)"
                    ));
                }
                if lit == "-0" {
                    return Err("number -0 is not the canonical encoding of 0".to_string());
                }
                if lit.parse::<i64>().is_err() {
                    return Err(format!("integer {lit} is outside signed 64 bits"));
                }
            }
            _ => i += 1,
        }
    }
    Ok(())
}

/// Whether `raw` has no whitespace outside its JSON strings (escapes respected).
fn compact_json(raw: &str) -> bool {
    let (mut in_string, mut escaped) = (false, false);
    for b in raw.bytes() {
        if in_string {
            match (escaped, b) {
                (true, _) => escaped = false,
                (false, b'\\') => escaped = true,
                (false, b'"') => in_string = false,
                _ => {}
            }
        } else if b == b'"' {
            in_string = true;
        } else if b.is_ascii_whitespace() {
            return false;
        }
    }
    true
}

/// The header keys, in the order the writers emit them; each is optional here,
/// and [`header_of`] checks which must be present.
const HEADER_KEYS: [&str; 15] = [
    "format", "minor", "tool", "program", "size", "visible", "roles", "model", "enumeration",
    "seed", "iterations", "first_miss_iteration", "first_miss_wall_ms", "uncovered_total",
    "encoding",
];

/// A header is accepted only in the form both writers emit: the known keys, in
/// [`HEADER_KEYS`] order, each once, compact; `minor` absent (minor 0) or 1, and
/// `roles` exactly with `minor`; `seed` and `iterations` integers and only in a
/// `sampled` file (JMC writes them there); the three online fields together and
/// integers (JMC may write -1). The other fields' types are [`header_of`]'s.
fn header_writer_form(text: &str, m: &serde_json::Map<String, Value>) -> Result<(), String> {
    if let Some(k) = m.keys().find(|k| !HEADER_KEYS.contains(&k.as_str())) {
        return Err(format!("unknown header key `{k}` (neither writer emits it)"));
    }
    if m.get("minor").is_some_and(|v| v.as_u64() == Some(0)) {
        return Err("the header has `\"minor\":0`; a minor-0 header has no `minor` key".to_string());
    }
    if m.contains_key("roles") != m.contains_key("minor") {
        return Err("the header has `roles` without `minor` or `minor` without `roles`".to_string());
    }
    let integer = |v: &Value| v.is_i64() || v.is_u64();
    for k in ["seed", "iterations"] {
        if let Some(v) = m.get(k) {
            if m.get("enumeration").and_then(Value::as_str) != Some("sampled") {
                return Err(format!("the header has `{k}` in a file that is not `sampled`"));
            }
            if !integer(v) {
                return Err(format!("the header's `{k}` is {v}, not an integer"));
            }
        }
    }
    let online = ["first_miss_iteration", "first_miss_wall_ms", "uncovered_total"];
    let present = online.iter().filter(|k| m.contains_key(**k)).count();
    if present != 0 && present != online.len() {
        return Err("the header has some of the online fields (first_miss_iteration, \
             first_miss_wall_ms, uncovered_total) but not all three"
            .to_string());
    }
    for k in online {
        if let Some(v) = m.get(k).filter(|v| !integer(v)) {
            return Err(format!("the header's `{k}` is {v}, not an integer"));
        }
    }
    let mut expected = String::from("{");
    for k in HEADER_KEYS {
        if let Some(v) = m.get(k) {
            if expected.len() > 1 {
                expected.push(',');
            }
            expected.push_str(&json_string(k));
            expected.push(':');
            expected.push_str(&v.to_string());
        }
    }
    expected.push('}');
    if text == expected {
        return Ok(());
    }
    let at = text.bytes().zip(expected.bytes()).take_while(|(a, b)| a == b).count();
    Err(format!(
        "the header is not in the form the writers emit (compact, each key once, in the order \
         format, minor, tool, program, size, visible, roles, model, enumeration, seed, iterations, \
         the online fields, encoding): it differs at byte {at}"
    ))
}

/// `JOIN-TOTAL`: the sum with one more uncovered line's `n`; `None` from the
/// first line that carries none.
fn add_n(total: Option<u128>, n: Option<u64>) -> Option<u128> {
    Some(total? + u128::from(n?))
}

/// A line's normal form (ruling Q8), for the test that JMC's lines are already
/// in it; `visible` as the file's header gives it.
pub(crate) fn normal_line(text: &str, visible: &[String]) -> Result<String, String> {
    parse_line(text, &sorted_names(visible)).map(|(key, _)| key)
}

pub(crate) fn header_of(text: &str) -> Result<FileHead, String> {
    let v: Value =
        serde_json::from_str(text).map_err(|e| format!("the header is not JSON: {e}"))?;
    let Value::Object(m) = v else {
        return Err("the header is not a JSON object".to_string());
    };
    header_writer_form(text, &m)?;
    let int = |k: &str| m.get(k).and_then(Value::as_i64);
    let string = |k: &str| -> Result<String, String> {
        match m.get(k) {
            Some(Value::String(s)) => Ok(s.clone()),
            _ => Err(format!("the header has no string `{k}`")),
        }
    };
    if int("format") != Some(1) {
        return Err("the header's `format` is not 1".to_string());
    }
    if int("encoding") != Some(1) {
        return Err("the header's `encoding` is not 1".to_string());
    }
    let Some(Value::Array(vis)) = m.get("visible") else {
        return Err("the header has no `visible` list".to_string());
    };
    let mut visible = Vec::with_capacity(vis.len());
    for x in vis {
        let Value::String(n) = x else {
            return Err("a `visible` name is not a string".to_string());
        };
        visible.push(n.clone());
    }
    if sorted_names(&visible).len() != visible.len() {
        return Err("the header's `visible` list names a role twice".to_string());
    }
    let roles = match m.get("minor") {
        None => None,
        Some(v) if v.as_u64() == Some(1) => {
            let Some(Value::Array(items)) = m.get("roles") else {
                return Err("the minor-1 header has no `roles` list".to_string());
            };
            let mut roles = Vec::with_capacity(items.len());
            for item in items {
                let Some(name) = item.as_str() else {
                    return Err("a `roles` name is not a string".to_string());
                };
                if name.is_empty() || name == "main" || name.starts_with('~') || !name.is_ascii() {
                    return Err(format!("invalid declared role name: {name:?}"));
                }
                roles.push(name.to_string());
            }
            if roles.windows(2).any(|w| w[0] >= w[1]) {
                return Err("the header's `roles` list is not sorted and unique".to_string());
            }
            if visible.iter().any(|n| !roles.contains(n)) {
                return Err("the header's `roles` list omits a visible name".to_string());
            }
            Some(roles)
        }
        Some(_) => return Err("unsupported header `minor` (expected 1, or no `minor` for minor 0)".to_string()),
    };
    let enumeration = match string("enumeration")?.as_str() {
        "complete" => Enumeration::Complete,
        "sampled" => Enumeration::Sampled,
        "bounded" => Enumeration::Bounded,
        "aborted" => Enumeration::Aborted,
        other => return Err(format!("unknown `enumeration` `{other}`")),
    };
    Ok(FileHead {
        tool: string("tool")?,
        program: string("program")?,
        size: string("size")?,
        model: string("model")?,
        visible,
        roles,
        enumeration,
    })
}

/// Minor 0 remains readable, but cannot establish equality of declarations.
pub(crate) fn compare_roles(
    spec: Option<&[String]>, imp: Option<&[String]>,
) -> Result<(), String> {
    match (spec, imp) {
        (Some(a), Some(b)) if a != b => {
            Err(format!("the two roles lists differ: {a:?} and {b:?}"))
        }
        (Some(_), Some(_)) => Ok(()),
        _ => {
            crate::conformance::report::warn_uncompared_roles();
            Ok(())
        }
    }
}

/// A file read whole: its header and, per line, its number, its normal form
/// and its summary. A duplicate line is refused (R4, ruling Q4).
pub(crate) struct ReadFile {
    pub(crate) head: FileHead,
    pub(crate) lines: Vec<(usize, String, CompactSummary)>,
    /// `JOIN-TOTAL`: each line's `n`, in line order.
    pub(crate) ns: Vec<Option<u64>>,
}

/// `CJ-MEM` (a): the two files of a join as the pairing check read them
/// ([`crate::conformance::check_pairing_keep`]), handed to the join so that it
/// does not read them again.
pub struct PreRead {
    pub(crate) spec: ReadFile,
    pub(crate) imp: ReadFile,
}

/// One line of a sorted file: its number, its normal form, its summary and
/// its `n`.
type ReadLine = (usize, String, CompactSummary, Option<u64>);

/// P5 amendment 1, C19: the refusal of a specification line with status `err`, in the pairing
/// check's words (the pairing check prefixes the file; the readers add it themselves).
pub(crate) fn c19_text(number: usize) -> String {
    format!("line {number} has status err (a specification raises no assertion)")
}

/// Whether a summary has a role with status `err`.
pub(crate) fn has_err(summary: &CompactSummary, names: &[String]) -> bool {
    names
        .iter()
        .any(|n| summary.sig.status(n) == Some(Status::Errored))
}

/// C19 on a specification read whole (the plain join, `online --spec`): it holds without the
/// pairing check (`--no-pairing-check`), as the readers' own refusals do.
pub(crate) fn refuse_spec_err(file: &ReadFile, path: &Path) -> Result<(), JoinError> {
    let names = sorted_names(&file.head.visible);
    match file.lines.iter().find(|(_, _, s)| has_err(s, &names)) {
        Some((n, _, _)) => Err(JoinError(format!("{}: {}", path.display(), c19_text(*n)))),
        None => Ok(()),
    }
}

pub(crate) fn read_file(path: &Path) -> Result<ReadFile, JoinError> {
    let raw = FileLines::open(path).map_err(|e| JoinError(format!("{}: {e}", path.display())))?;
    read_lines(path, raw)
}

/// [`read_file`]'s body over any reader (`path` names the file in refusals).
/// `CJ-MEM` (b): the file is read a line at a time, not whole. A read error or
/// invalid UTF-8 anywhere in the file still refuses it before any line's own
/// refusal, as `read_to_string` did: on a line's refusal the rest of the file is
/// read through first (`FileLines::rest_error`).
pub(crate) fn read_lines<R: std::io::BufRead>(
    path: &Path,
    mut raw: FileLines<R>,
) -> Result<ReadFile, JoinError> {
    let at = |line: Option<usize>, what: String| {
        JoinError(match line {
            Some(n) => format!("{}: line {n}: {what}", path.display()),
            None => format!("{}: {what}", path.display()),
        })
    };
    let first = match raw.next_line() {
        Err(e) => return Err(at(None, e)),
        Ok(None) => return Err(at(None, "the file is empty".to_string())),
        Ok(Some(l)) => l,
    };
    let refuse = |raw: &mut FileLines<R>, e: JoinError| -> JoinError {
        match raw.rest_error() {
            Some(io) => at(None, io),
            None => e,
        }
    };
    let head = match header_of(&first) {
        Ok(h) => h,
        Err(e) => return Err(refuse(&mut raw, at(Some(1), e))),
    };
    let names = sorted_names(&head.visible);
    let mut seen = SeenKeys::default();
    let mut lines: Vec<(usize, String, CompactSummary)> = Vec::new();
    let mut ns = Vec::new();
    let mut number = 1;
    loop {
        let l = match raw.next_line() {
            Err(e) => return Err(at(None, e)),
            Ok(None) => break,
            Ok(Some(l)) => l,
        };
        number += 1;
        let (mut key, summary, n) = match parse_line_n(&l, &names) {
            Ok(x) => x,
            Err(e) => return Err(refuse(&mut raw, at(Some(number), e))),
        };
        // `CJ-MEM` (e): the key at its length (the normal form is built by pushes).
        key.shrink_to_fit();
        // `CJ-MEM` (c): the duplicate check holds no second copy of the key.
        if let Some(earlier) = seen.check(&key, |i| (lines[i].0, lines[i].1.as_str())) {
            // As the pairing check and JMC's reader print it (C6).
            return Err(refuse(
                &mut raw,
                JoinError(format!("{}: line {number} repeats line {earlier}", path.display())),
            ));
        }
        if !seen.add_indexed(&key, lines.len()) {
            // Another key holds this hash: this one is kept here too (rare).
            seen.add_owned(key.clone(), number);
        }
        lines.push((number, key, summary));
        ns.push(n);
    }
    Ok(ReadFile { head, lines, ns })
}

/// `CJ-MEM` (b): a summary file's lines, split as `str::lines` splits them (at
/// `\n`, a `\r` before it dropped), refused as `read_to_string` refuses the
/// whole file: a read error anywhere wins over invalid UTF-8 anywhere, which
/// wins over every line's own refusal. `R` is the file's reader (tests inject
/// one).
pub(crate) struct FileLines<R = summary_io::SummaryReader> {
    reader: R,
    buf: Vec<u8>,
}

/// A line that could not be read: a read error (its text) or invalid UTF-8.
enum LineError {
    Read(String),
    Utf8,
}

impl FileLines {
    /// The file at `path`, decompressed if it is gzip (`N2`, `summary_io::open`).
    pub(crate) fn open(path: &Path) -> Result<Self, String> {
        Ok(Self::from_reader(
            summary_io::open(path).map_err(|e| e.to_string())?,
        ))
    }
}

impl<R: std::io::BufRead> FileLines<R> {
    pub(crate) fn from_reader(reader: R) -> Self {
        Self { reader, buf: Vec::new() }
    }

    fn raw_line(&mut self) -> Result<Option<String>, LineError> {
        self.buf.clear();
        let n = self
            .reader
            .read_until(b'\n', &mut self.buf)
            .map_err(|e| LineError::Read(e.to_string()))?;
        if n == 0 {
            return Ok(None);
        }
        if self.buf.last() == Some(&b'\n') {
            self.buf.pop();
            if self.buf.last() == Some(&b'\r') {
                self.buf.pop();
            }
        }
        match std::str::from_utf8(&self.buf) {
            Ok(t) => Ok(Some(t.to_owned())),
            Err(_) => Err(LineError::Utf8),
        }
    }

    /// The next line, `Ok(None)` at the end; `Err` is the text
    /// `read_to_string` gives for the file (on invalid UTF-8 the rest is read
    /// first: a later read error is the file's refusal).
    pub(crate) fn next_line(&mut self) -> Result<Option<String>, String> {
        match self.raw_line() {
            Ok(l) => Ok(l),
            Err(LineError::Read(e)) => Err(e),
            Err(LineError::Utf8) => Err(self.rest_error().unwrap_or_else(utf8_refusal)),
        }
    }

    /// After a line's refusal (or invalid UTF-8): the error `read_to_string`
    /// would have given first, if the rest of the file has one: a read error,
    /// else invalid UTF-8.
    pub(crate) fn rest_error(&mut self) -> Option<String> {
        let mut utf8 = false;
        loop {
            match self.raw_line() {
                Ok(Some(_)) => {}
                Ok(None) => return utf8.then(utf8_refusal),
                Err(LineError::Read(e)) => return Some(e),
                Err(LineError::Utf8) => utf8 = true,
            }
        }
    }
}

/// `read_to_string`'s text for a file that is not UTF-8.
fn utf8_refusal() -> String {
    std::io::Error::new(std::io::ErrorKind::InvalidData, "stream did not contain valid UTF-8").to_string()
}

/// `CJ-MEM` (c): the keys seen so far, for the duplicate check, without a
/// second copy of keys the caller keeps itself. A key is found by its hash and
/// compared in full; a key the caller does not keep, or one whose hash an
/// earlier, different key already holds, is stored here (`own`).
#[derive(Default)]
pub(crate) struct SeenKeys {
    by_hash: HashMap<u64, usize>,
    own: HashMap<String, usize>,
}

impl SeenKeys {
    fn hash(key: &str) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut h);
        h.finish()
    }

    /// The line number of an earlier line with `key`; `kept(i)` is the
    /// caller's `i`-th kept key and its line number.
    pub(crate) fn check<'a>(
        &self,
        key: &str,
        kept: impl Fn(usize) -> (usize, &'a str),
    ) -> Option<usize> {
        if let Some(&i) = self.by_hash.get(&Self::hash(key)) {
            let (number, k) = kept(i);
            if k == key {
                return Some(number);
            }
        }
        self.own.get(key).copied()
    }

    /// `key` (not seen before) kept by the caller at index `i`.
    pub(crate) fn add_indexed(&mut self, key: &str, i: usize) -> bool {
        match self.by_hash.entry(Self::hash(key)) {
            std::collections::hash_map::Entry::Vacant(v) => {
                v.insert(i);
                true
            }
            std::collections::hash_map::Entry::Occupied(_) => false,
        }
    }

    /// `key` (not seen before) not kept by the caller, first on line `number`.
    pub(crate) fn add_owned(&mut self, key: String, number: usize) {
        self.own.insert(key, number);
    }
}

/// `conf-join spec.jsonl impl.jsonl` (J3-3): the specification's lines into a
/// `SetIndex`, each implementation line queried with `covers`. Refused (`Err`):
/// a file that does not parse (R1, R2), a duplicate line (R4), unequal
/// `visible` lists, a specification whose `enumeration` is not `complete`.
/// `model` must agree.
pub fn conf_join(spec: &Path, imp: &Path) -> Result<JoinReport, JoinError> {
    conf_join_with(spec, imp, JoinSeams::default())
}

/// `DECIDE`: [`conf_join`], then every uncovered line classified (violation,
/// false alarm, unresolved) under the state budget `budget` per line. The
/// verdict and the exit code are [`conf_join`]'s.
pub fn conf_join_decide(spec: &Path, imp: &Path, budget: u64) -> Result<JoinReport, JoinError> {
    conf_join_inner(spec, imp, JoinSeams::default(), Some(budget), None)
}

/// [`conf_join`] with `B`'s test seams.
pub(crate) fn conf_join_with(
    spec: &Path,
    imp: &Path,
    seams: JoinSeams,
) -> Result<JoinReport, JoinError> {
    conf_join_inner(spec, imp, seams, None, None)
}

/// `CJ-MEM` (a): [`conf_join`] (`decide` `None`) or [`conf_join_decide`] on
/// the files the pairing check already read (`pre`, from the same `spec` and
/// `imp`); `None` reads them as those do.
pub fn conf_join_pre(
    spec: &Path,
    imp: &Path,
    decide: Option<u64>,
    pre: Option<PreRead>,
) -> Result<JoinReport, JoinError> {
    conf_join_inner(spec, imp, JoinSeams::default(), decide, pre)
}

fn conf_join_inner(
    spec: &Path,
    imp: &Path,
    seams: JoinSeams,
    decide: Option<u64>,
    pre: Option<PreRead>,
) -> Result<JoinReport, JoinError> {
    use std::time::{Duration, Instant};
    let _ = &seams;
    let join_started = Instant::now();
    let t = Instant::now();
    // `index_ms` holds the specification's read as before; with `pre` the files
    // were read by the pairing check, outside the join's timings.
    let (s, i, mut index_wall) = match pre {
        Some(PreRead { spec, imp }) => (spec, imp, Duration::ZERO),
        None => {
            let s = read_file(spec)?;
            let w: Duration = t.elapsed();
            (s, read_file(imp)?, w)
        }
    };
    if s.head.enumeration != Enumeration::Complete {
        return Err(JoinError(format!(
            "{}: the specification is `{}`, not `complete`",
            spec.display(),
            s.head.enumeration.name()
        )));
    }
    refuse_spec_err(&s, spec)?;
    if s.head.model != i.head.model {
        return Err(JoinError(format!(
            "the two models differ: {} and {}",
            s.head.model, i.head.model
        )));
    }
    if s.head.visible != i.head.visible {
        return Err(JoinError(format!(
            "the two files' `visible` lists differ: {:?} and {:?}",
            s.head.visible, i.head.visible
        )));
    }
    compare_roles(s.head.roles.as_deref(), i.head.roles.as_deref()).map_err(JoinError)?;
    let t = Instant::now();
    #[cfg(test)]
    if let Some(d) = seams.index_delay {
        std::thread::sleep(d);
    }
    // `CJ-MEM` (d): each specification signature moved into the index; the
    // line keeps its number, key and order (the decided post-pass reads them).
    let spec_head = s.head;
    let mut spec_lines: Vec<(usize, String, OrdCounts)> = Vec::with_capacity(s.lines.len());
    let mut index = SetIndex::new();
    for (number, key, summary) in s.lines {
        let CompactSummary { hash, sig, sig_est, ord } = summary;
        index.insert_sig_owned(hash, sig, sig_est, &ord);
        spec_lines.push((number, key, ord));
    }
    index_wall += t.elapsed();
    let t = Instant::now();
    #[cfg(test)]
    if let Some(d) = seams.lookup_delay {
        std::thread::sleep(d);
    }
    let mut uncovered = Vec::new();
    let mut uncovered_total = Some(0);
    for ((_, key, summary), n) in i.lines.iter().zip(&i.ns) {
        let class = match index.covers(summary).1 {
            Covers::Found(_) => continue,
            Covers::NoBucket => MissClass::NoBucket,
            Covers::NoSig => MissClass::NoSlot,
            Covers::NotFound => MissClass::NotFound,
        };
        uncovered.push((class, key.clone()));
        uncovered_total = add_n(uncovered_total, *n);
    }
    let lookup_wall = t.elapsed();
    let mut shape = crate::conformance::measure::Shape::default();
    let names = sorted_names(&i.head.visible);
    for (_, key, summary) in &i.lines {
        let (v, b, m, p) = crate::conformance::measure::Shape::summary_counts(
            &summary.sig,
            &summary.ord,
            &names,
            key.len(),
        );
        shape.add_summary_counts(v, b, m, p);
    }
    let verdict = if !uncovered.is_empty() {
        Verdict::Violation
    } else if i.head.enumeration == Enumeration::Sampled {
        Verdict::NoVerdict
    } else {
        Verdict::Conforms
    };
    let mut report = JoinReport {
        spec_lines: spec_lines.len(),
        impl_lines: i.lines.len(),
        spec: spec_head,
        imp: i.head,
        verdict,
        uncovered,
        uncovered_total,
        index_ms: index_wall.as_millis(),
        lookup_ms: lookup_wall.as_millis(),
        join_ms: join_started.elapsed().as_millis(),
        shape,
        merge: None,
        decide: None,
        witness: None,
    };
    // `DECIDE`: after the join, outside its timings; the specification's
    // orders of the `not-found` lines' signatures only.
    if let Some(budget) = decide {
        let t = Instant::now();
        let wanted: HashSet<&str> = report
            .uncovered
            .iter()
            .filter(|(c, _)| *c == MissClass::NotFound)
            .map(|(_, k)| sig_key(k))
            .collect();
        let mut groups: HashMap<&str, Vec<Vec<u16>>> = HashMap::new();
        for (number, key, ord) in &spec_lines {
            let g = sig_key(key);
            if wanted.contains(g) {
                groups.entry(g).or_default().push(ord_u16(ord, spec, *number)?);
            }
        }
        let mut d = DecideReport::new(budget);
        for (class, key) in &report.uncovered {
            let group = match class {
                MissClass::NotFound => groups.get(sig_key(key)).map_or(&[][..], Vec::as_slice),
                MissClass::NoBucket | MissClass::NoSlot => &[],
            };
            d.push(decide_entry(key, &names, group, budget)?);
        }
        d.ms = t.elapsed().as_millis();
        report.decide = Some(d);
    }
    Ok(report)
}

// ------------------------------------------------------------ sorted merge --

/// `SORTED-JOIN` (owner's decision, 2026-11-02): one summary file read as a
/// stream of lines in byte order of their normal form (the order both
/// exporters write), each line parsed and checked against the previous one:
/// a repeat is the duplicate refusal, a descent the "not sorted" refusal.
struct SortedReader {
    path: PathBuf,
    names: Vec<String>,
    lines: std::io::Lines<summary_io::SummaryReader>,
    /// The number of the last line handed out (the header is line 1).
    number: usize,
    last_key: Option<String>,
    /// The number of the line `last_key` came from (with a `filter`, not always `number - 1`).
    last_number: usize,
    /// Lines handed out so far (the file's summary count at EOF).
    count: usize,
    /// C19: set on the specification side; a line with status `err` is refused.
    refuse_err: bool,
    /// Only the lines in this slice are handed out (the others are skipped
    /// unchecked); `None`: every line.
    filter: Option<crate::conformance::slice::Slice>,
}

impl SortedReader {
    fn open(path: &Path) -> Result<(FileHead, SortedReader), JoinError> {
        use std::io::BufRead as _;
        let at = |line: Option<usize>, what: String| {
            JoinError(match line {
                Some(n) => format!("{}: line {n}: {what}", path.display()),
                None => format!("{}: {what}", path.display()),
            })
        };
        let mut lines = summary_io::open(path)
            .map_err(|e| at(None, e.to_string()))?
            .lines();
        let first = match lines.next() {
            Some(Ok(l)) => l,
            Some(Err(e)) => return Err(at(Some(1), e.to_string())),
            None => return Err(at(None, "the file is empty".to_string())),
        };
        let head = header_of(&first).map_err(|e| at(Some(1), e))?;
        let names = sorted_names(&head.visible);
        Ok((
            head,
            SortedReader {
                path: path.to_path_buf(),
                names,
                lines,
                number: 1,
                last_key: None,
                last_number: 0,
                count: 0,
                refuse_err: false,
                filter: None,
            },
        ))
    }

    fn at(&self, what: String) -> JoinError {
        JoinError(format!("{}: line {}: {what}", self.path.display(), self.number))
    }

    /// The next line: its number, its normal form, its summary and its `n`;
    /// `None` at EOF.
    fn next(&mut self) -> Result<Option<ReadLine>, JoinError> {
        let l = loop {
            let Some(l) = self.lines.next() else {
                return Ok(None);
            };
            self.number += 1;
            let l = l.map_err(|e| self.at(e.to_string()))?;
            match &self.filter {
                Some(f) if !f.matches_line(&l).map_err(|e| self.at(e))? => continue,
                _ => break l,
            }
        };
        let (key, summary, n) = parse_line_n(&l, &self.names).map_err(|e| self.at(e))?;
        if self.refuse_err && has_err(&summary, &self.names) {
            return Err(JoinError(format!(
                "{}: {}",
                self.path.display(),
                c19_text(self.number)
            )));
        }
        if let Some(prev) = &self.last_key {
            match key.as_str().cmp(prev.as_str()) {
                std::cmp::Ordering::Equal => {
                    return Err(JoinError(format!(
                        "{}: line {} repeats line {}",
                        self.path.display(),
                        self.number,
                        self.last_number
                    )));
                }
                std::cmp::Ordering::Less => {
                    return Err(self.at(format!(
                        "the file is not sorted: the line precedes line {} in byte order \
                         (re-export it, or join without --merge)",
                        self.last_number
                    )));
                }
                std::cmp::Ordering::Greater => {}
            }
        }
        self.last_key = Some(key.clone());
        self.last_number = self.number;
        self.count += 1;
        Ok(Some((self.number, key, summary, n)))
    }
}

/// The signature part of a normal-form line: the text before its `"counts"`
/// member (the statuses and the words), which `render_line` writes last and
/// follows only with numbers, so the last occurrence of `,"counts":` is the
/// member's (an earlier one can only come from a role named `counts`). Signature
/// keys are prefix-free, as a key ends where the `words` object closes, so byte
/// order of the lines and byte order of their keys agree: the merge's advance
/// loop rests on this.
fn sig_key(key: &str) -> &str {
    match key.rfind(",\"counts\":") {
        Some(i) => &key[..i],
        None => key,
    }
}

/// A group of specification lines of one signature, as the index the old join
/// would hold for that signature alone.
struct SpecGroup {
    key: String,
    index: SetIndex,
    lines: usize,
    /// DECIDE: line numbers and full-width orders, converted only for a NotFound miss.
    /// Empty without `--decide`.
    orders: Vec<(usize, OrdCounts)>,
}

/// `SORTED-JOIN`: `conf-join --merge spec.jsonl impl.jsonl`, the same verdict,
/// classes and report as [`conf_join`], with both files read as sorted
/// streams: one specification group (one signature's orders in a [`SetIndex`])
/// is held at a time, and every implementation line is one probe against the
/// group of its signature. Memory: the largest group, the read buffers and
/// lookahead, the distinct shape hashes of the specification (16 bytes each
/// plus the table's overhead), and each miss's class, hash and line (the
/// report's output). A report comes only after both files are read to their
/// end, whatever the verdict so far, so a pair with a malformed or repeated line
/// anywhere is refused, as the in-memory join refuses it; an out-of-order line
/// is this reader's own refusal. The first refusal met returns at once.
pub fn conf_join_merge(spec: &Path, imp: &Path) -> Result<JoinReport, JoinError> {
    conf_join_merge_inner(spec, imp, None)
}

/// `DECIDE`: [`conf_join_merge`] with every uncovered line classified as by
/// [`conf_join_decide`], each against the group in hand when it misses (the
/// decision's time is excluded from the lookup and join timings).
pub fn conf_join_merge_decide(
    spec: &Path,
    imp: &Path,
    budget: u64,
) -> Result<JoinReport, JoinError> {
    conf_join_merge_inner(spec, imp, Some(budget))
}

/// How much of a coverage slice the implementation reaches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverReport {
    /// The slice's name.
    pub name: String,
    /// The specification lines in the slice (distinct words: the file's lines are distinct).
    pub slice: usize,
    /// The slice's lines the implementation's file does not contain.
    pub uncovered: usize,
}

impl CoverReport {
    /// The slice's lines the implementation contains.
    pub fn covered(&self) -> usize {
        self.slice - self.uncovered
    }

    /// Whether the implementation contains at least one line of the slice.
    pub fn reached(&self) -> bool {
        self.covered() > 0
    }
}

/// The reverse merge join (`slice` of `spec` ⊆ `imp`): the specification's lines
/// in the slice, each probed against the implementation's lines as [`conf_join_merge`] probes the
/// implementation's against the specification's. Both files are read as sorted streams; the
/// implementation's file is the indexed side here, so it must be `complete`, and its lines with
/// status `err` are not refused (the C19 refusal is the specification's).
pub fn conf_join_cover(
    spec: &Path,
    imp: &Path,
    slice: &crate::conformance::slice::Slice,
) -> Result<CoverReport, JoinError> {
    let r = conf_join_merge_inner_with(imp, spec, None, false, Some(slice.clone()))?;
    Ok(CoverReport {
        name: slice.name.clone(),
        slice: r.impl_lines,
        uncovered: r.uncovered.len(),
    })
}

fn conf_join_merge_inner(
    spec: &Path,
    imp: &Path,
    decide: Option<u64>,
) -> Result<JoinReport, JoinError> {
    conf_join_merge_inner_with(spec, imp, decide, true, None)
}

/// [`conf_join_merge_inner`]; `refuse_err`: C19 on the `spec` side; `filter`: only the `imp`
/// side's lines in the slice are joined.
fn conf_join_merge_inner_with(
    spec: &Path,
    imp: &Path,
    decide: Option<u64>,
    refuse_err: bool,
    filter: Option<crate::conformance::slice::Slice>,
) -> Result<JoinReport, JoinError> {
    use std::time::{Duration, Instant};
    let keep = decide.is_some();
    let mut decided = decide.map(DecideReport::new);
    let mut decide_wall = Duration::ZERO;
    let join_started = Instant::now();
    let (shead, mut sr) = SortedReader::open(spec)?;
    // C19: the specification side refuses a line with status `err`.
    sr.refuse_err = refuse_err;
    let (ihead, mut ir) = SortedReader::open(imp)?;
    ir.filter = filter;
    if shead.enumeration != Enumeration::Complete {
        return Err(JoinError(format!(
            "{}: the specification is `{}`, not `complete`",
            spec.display(),
            shead.enumeration.name()
        )));
    }
    if shead.model != ihead.model {
        return Err(JoinError(format!(
            "the two models differ: {} and {}",
            shead.model, ihead.model
        )));
    }
    if shead.visible != ihead.visible {
        return Err(JoinError(format!(
            "the two files' `visible` lists differ: {:?} and {:?}",
            shead.visible, ihead.visible
        )));
    }
    compare_roles(shead.roles.as_deref(), ihead.roles.as_deref()).map_err(JoinError)?;
    let names = sorted_names(&ihead.visible);
    let mut index_wall = Duration::ZERO;
    let mut lookup_wall = Duration::ZERO;
    let mut shapes: HashSet<crate::conformance::compact::SigHash> = HashSet::new();
    let mut spec_groups = 0usize;
    let mut max_group = 0usize;
    // The specification's lookahead line and current group.
    let t = Instant::now();
    let mut ahead = sr.next()?;
    index_wall += t.elapsed();
    let mut group: Option<SpecGroup> = None;
    // Loads the next group from the lookahead; `None` at EOF. `DECIDE`: the
    // time spent keeping the group's count vectors is added to `prep` (it is
    // charged to `decide_ms`, not to the index phase).
    let load = |ahead: &mut Option<ReadLine>,
                    sr: &mut SortedReader,
                    shapes: &mut HashSet<crate::conformance::compact::SigHash>,
                    prep: &mut Duration|
     -> Result<Option<SpecGroup>, JoinError> {
        let Some((number, key, summary, _)) = ahead.take() else {
            return Ok(None);
        };
        let gk = sig_key(&key).to_owned();
        let mut index = SetIndex::new();
        let mut orders = Vec::new();
        shapes.insert(summary.hash);
        index.insert(&summary);
        if keep {
            let t = Instant::now();
            orders.push((number, summary.ord.clone()));
            *prep += t.elapsed();
        }
        let mut lines = 1usize;
        loop {
            match sr.next()? {
                None => break,
                Some((n, k, s, sn)) => {
                    if sig_key(&k) == gk {
                        shapes.insert(s.hash);
                        index.insert(&s);
                        if keep {
                            let t = Instant::now();
                            orders.push((n, s.ord.clone()));
                            *prep += t.elapsed();
                        }
                        lines += 1;
                    } else {
                        *ahead = Some((n, k, s, sn));
                        break;
                    }
                }
            }
        }
        Ok(Some(SpecGroup { key: gk, index, lines, orders }))
    };
    // The misses in file order, their class decided at the end where it
    // depends on the whole specification (no-bucket vs no-slot).
    let mut misses: Vec<(Option<MissClass>, crate::conformance::compact::SigHash, String)> =
        Vec::new();
    let mut uncovered_total = Some(0);
    let mut shape = crate::conformance::measure::Shape::default();
    let mut impl_lines = 0usize;
    loop {
        let t = Instant::now();
        let line = ir.next()?;
        let Some((_, key, summary, n)) = line else {
            lookup_wall += t.elapsed();
            break;
        };
        impl_lines += 1;
        let (v, b, m, p) = crate::conformance::measure::Shape::summary_counts(
            &summary.sig,
            &summary.ord,
            &names,
            key.len(),
        );
        shape.add_summary_counts(v, b, m, p);
        let ik = sig_key(&key);
        // Advance the specification to the first group whose key is >= ik (its
        // loading time counts for the index phase, not the lookup phase).
        let mut loaded = Duration::ZERO;
        let mut found: Option<Covers> = None;
        loop {
            match &group {
                Some(g) if g.key.as_str() < ik => {
                    group = None;
                }
                Some(g) if g.key.as_str() == ik => {
                    found = Some(g.index.covers(&summary).1);
                    break;
                }
                Some(_) => break,
                None => {
                    let t2 = Instant::now();
                    let mut prep = Duration::ZERO;
                    let next = load(&mut ahead, &mut sr, &mut shapes, &mut prep)?;
                    let d = t2.elapsed();
                    index_wall += d.saturating_sub(prep);
                    loaded += d;
                    decide_wall += prep;
                    match next {
                        Some(g) => {
                            spec_groups += 1;
                            max_group = max_group.max(g.lines);
                            group = Some(g);
                        }
                        None => break,
                    }
                }
            }
        }
        // `DECIDE`: a miss is decided here, against the group in hand (none
        // for a missing group: `k = 0`).
        let mut decided_ms = Duration::ZERO;
        if let (Some(d), Some(budget)) = (decided.as_mut(), decide) {
            if !matches!(found, Some(Covers::Found(_))) {
                let t2 = Instant::now();
                let group = match (&found, &group) {
                    (Some(Covers::NotFound), Some(g)) => g.orders.iter()
                        .map(|(n, o)| ord_u16(o, spec, *n))
                        .collect::<Result<Vec<_>, _>>()?,
                    _ => Vec::new(),
                };
                d.push(decide_entry(&key, &names, &group, budget)?);
                decided_ms = t2.elapsed();
                decide_wall += decided_ms;
            }
        }
        match found {
            Some(Covers::Found(_)) => {}
            Some(Covers::NotFound) => {
                misses.push((Some(MissClass::NotFound), summary.hash, key));
                uncovered_total = add_n(uncovered_total, n);
            }
            // The group is built from this signature, so its own index holds it.
            Some(Covers::NoBucket) | Some(Covers::NoSig) => {
                unreachable!("conformance: a group's index holds its own signature")
            }
            // A missing group: the class is decided at the end.
            None => {
                misses.push((None, summary.hash, key));
                uncovered_total = add_n(uncovered_total, n);
            }
        }
        lookup_wall += t.elapsed().saturating_sub(loaded + decided_ms);
    }
    // Drain the specification: the remaining groups are read (their order and
    // uniqueness checked, their shapes recorded) and dropped.
    let t = Instant::now();
    drop(group.take());
    let mut prep = Duration::ZERO;
    while let Some(g) = load(&mut ahead, &mut sr, &mut shapes, &mut prep)? {
        spec_groups += 1;
        max_group = max_group.max(g.lines);
    }
    index_wall += t.elapsed().saturating_sub(prep);
    decide_wall += prep;
    let uncovered: Vec<(MissClass, String)> = misses
        .into_iter()
        .map(|(c, h, key)| {
            (
                c.unwrap_or(if shapes.contains(&h) {
                    MissClass::NoSlot
                } else {
                    MissClass::NoBucket
                }),
                key,
            )
        })
        .collect();
    let verdict = if !uncovered.is_empty() {
        Verdict::Violation
    } else if ihead.enumeration == Enumeration::Sampled {
        Verdict::NoVerdict
    } else {
        Verdict::Conforms
    };
    Ok(JoinReport {
        spec_lines: sr.count,
        impl_lines,
        spec: shead,
        imp: ihead,
        verdict,
        uncovered,
        uncovered_total,
        index_ms: index_wall.as_millis(),
        lookup_ms: lookup_wall.as_millis(),
        join_ms: join_started.elapsed().saturating_sub(decide_wall).as_millis(),
        shape,
        merge: Some(MergeStats { spec_groups, max_group_lines: max_group }),
        decide: decided.map(|mut d| {
            d.ms = decide_wall.as_millis();
            d
        }),
        witness: None,
    })
}
