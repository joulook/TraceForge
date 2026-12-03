//! `parse_dbg` and its thread-local `DBG_CACHE`, tested from its doc comments:
//! the parse of a value's `Debug` text is cached per thread by the text (complete parses only,
//! at most `DBG_CACHE_ENTRIES` = 65536 texts); a parse error is the parser's and never cached;
//! the rendering with thread names and the payload check depend on the execution and are not
//! cached. So every encoding and every refusal must be the same on a cache hit as on a miss.
//!
//! Only crate-visible items are used (`encode_generic`, `export_with`,
//! `export_partitioned_with`), so a cache miss is forced by a text never seen on the thread:
//! each test runs on its own thread (libtest), and the values carry a per-test marker.
//! Expected encodings are written by hand from the format (`{"t":Name,"f":[..]}` for a tuple
//! struct, a thread id as its name's JSON string).

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::conformance::config::{ConfBuilder, ConfConfig, Engine, IndexKind};
use crate::conformance::export_p::{export_partitioned_with, ExportPSeams};
use crate::conformance::interchange::{
    encode_generic, export_with, ExportSeams, ThreadName, ThreadNames,
};
use crate::conformance::interchange_default_tests::{header, named};
use crate::msg::Val;
use crate::thread::{construct_thread_id, ThreadId};
use crate::{Config, ConsType};

fn scratch(name: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let d = std::env::temp_dir().join(format!(
        "dbgcache-{}-{name}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[derive(Clone, Debug, PartialEq)]
struct Mk(u64, u64);

#[derive(Clone, Debug, PartialEq)]
enum Msg {
    Owner(ThreadId),
    Pair(u32, Vec<u8>),
    Unit,
}

/// `Debug` text that never parses (`@@`), or parses a prefix and leaves text (`Mk(1, 2) junk`).
#[derive(Clone, PartialEq)]
struct Bad(u8);
impl std::fmt::Debug for Bad {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            0 => write!(f, "@@"),
            _ => write!(f, "Mk(1, 2) junk"),
        }
    }
}

fn enc<T: crate::msg::Message + 'static>(v: T, names: &ThreadNames) -> Result<String, String> {
    encode_generic(&Val::new(v), names).map_err(|e| format!("{e:?}"))
}

fn names(pairs: &[(u32, ThreadName)]) -> ThreadNames {
    pairs.iter().cloned().collect()
}

// ------------------------------------------------------------------ item 1 --

/// An encoding to run and its expected text (empty: compared with the uncached encoding only).
type Case = (Box<dyn Fn() -> Result<String, String>>, &'static str);

#[test]
fn hit_equals_miss_for_plain_values() {
    let cases: Vec<Case> = vec![
        (
            Box::new(move || enc(Mk(900_001, 7), &ThreadNames::new())),
            "{\"t\":\"Mk\",\"f\":[900001,7]}",
        ),
        (
            Box::new(move || enc(Msg::Pair(900_002, vec![1, 2]), &ThreadNames::new())),
            "",
        ),
        (Box::new(move || enc(Msg::Unit, &ThreadNames::new())), ""),
        (
            Box::new(move || enc(900_003u64, &ThreadNames::new())),
            "900003",
        ),
    ];
    for (f, want) in cases {
        let miss = f();
        let hit = f();
        assert!(miss.is_ok(), "{miss:?}");
        assert_eq!(hit, miss, "cache hit differs from the miss");
        if !want.is_empty() {
            assert_eq!(miss.unwrap(), want);
        }
    }
}

/// The same `Debug` text `ThreadId { opaque_id: 1 }` rendered under different names: each call
/// uses its own names, never a name from an earlier (cached) call.
#[test]
fn thread_ids_render_with_the_current_names() {
    let t = construct_thread_id(1);
    let a = names(&[(1, ThreadName::Named("alice".into()))]);
    let b = names(&[(1, ThreadName::Named("bob".into()))]);
    let first = enc(Msg::Owner(t), &a).unwrap();
    let second = enc(Msg::Owner(t), &b).unwrap();
    let third = enc(Msg::Owner(t), &a).unwrap();
    assert!(
        first.contains("\"alice\"") && !first.contains("bob"),
        "{first}"
    );
    assert!(
        second.contains("\"bob\"") && !second.contains("alice"),
        "{second}"
    );
    assert_eq!(third, first);
    assert_eq!(second, first.replace("alice", "bob"));
    // The errors of the rendering, after a hit: a conflict, an unnamed thread, a missing one.
    let conflict = names(&[(1, ThreadName::Conflict("x".into(), "y".into()))]);
    let unnamed = names(&[(1, ThreadName::Unnamed)]);
    for (n, what) in [
        (&conflict, "conflict"),
        (&unnamed, "unnamed"),
        (&ThreadNames::new(), "missing"),
    ] {
        let e1 = enc(Msg::Owner(t), n);
        let e2 = enc(Msg::Owner(t), n);
        assert!(e1.is_err(), "{what}: {e1:?}");
        assert_eq!(e1, e2, "{what}");
    }
    // And a good rendering after the errors.
    assert_eq!(enc(Msg::Owner(t), &b).unwrap(), second);
}

fn cc(visible: &[&str], payload: &[&str], threads: usize) -> ConfConfig {
    let mut b = ConfBuilder::new()
        .config(
            Config::builder()
                .with_cons_type(ConsType::Bag)
                .with_seed(0)
                .build(),
        )
        .visible_threads(visible.iter().map(|s| (*s).to_owned()))
        .payload_names(payload.iter().map(|s| (*s).to_owned()))
        .index(IndexKind::Set);
    b = if threads > 1 {
        b.engine(Engine::SverifyP).threads(threads)
    } else {
        b.engine(Engine::Stateful)
    };
    b.build().expect("a configuration")
}

/// A thread named `name` is spawned first (so it is `t1` in every run), and `v` sends its id.
fn owner_program(name: &'static str) -> impl Fn() + Send + Sync + 'static {
    move || {
        let x = named(name, || {});
        let id = x.thread().id();
        x.join().unwrap();
        let me_v = named("v", move || {
            let me = crate::thread::current().id();
            crate::send_msg(me, Msg::Owner(id));
        });
        me_v.join().unwrap();
    }
}

fn export_text(
    cc: &ConfConfig,
    p: impl Fn() + Send + Sync + 'static,
    out: &Path,
) -> Result<String, String> {
    export_with(cc, p, &header("dc"), out, ExportSeams::default())
        .map(|_| std::fs::read_to_string(out).unwrap())
        .map_err(|e| e.to_string())
}

/// Two exports on one thread, the same `Debug` text of the thread id, different names: the
/// second export's line names its own thread.
#[test]
fn two_runs_on_one_thread_use_their_own_names() {
    let d = scratch("names");
    let a = export_text(
        &cc(&["v"], &["alice"], 1),
        owner_program("alice"),
        &d.join("a"),
    )
    .unwrap();
    let b = export_text(&cc(&["v"], &["bob"], 1), owner_program("bob"), &d.join("b")).unwrap();
    assert!(a.contains("\"alice\""), "{a}");
    assert!(b.contains("\"bob\"") && !b.contains("alice"), "{b}");
    assert_eq!(b.replace("bob", "alice"), a, "only the name differs");
}

// ------------------------------------------------------------------ item 2 --

#[test]
fn parse_errors_are_the_same_on_every_call() {
    let none = ThreadNames::new();
    for k in [0u8, 1] {
        let e1 = enc(Bad(k), &none);
        let e2 = enc(Bad(k), &none);
        let e3 = enc(Bad(k), &none);
        assert!(e1.is_err(), "Bad({k}): {e1:?}");
        assert!(
            e1.as_ref().unwrap_err().contains("Unparsed"),
            "Bad({k}): {e1:?}"
        );
        assert_eq!(e1, e2);
        assert_eq!(e2, e3);
    }
    // The prefix of the partial parse (`Mk(1, 2)`) is a valid text of its own: its encoding is
    // unaffected by the failed partial parse before it, and vice versa.
    let before = enc(Bad(1), &none);
    assert_eq!(enc(Mk(1, 2), &none).unwrap(), "{\"t\":\"Mk\",\"f\":[1,2]}");
    assert_eq!(enc(Bad(1), &none), before);
    // Exact positions: `@@` fails at 0; `Mk(1, 2) junk` at 8 (after the complete value).
    assert!(
        enc(Bad(0), &none).unwrap_err().contains("at: 0"),
        "{:?}",
        enc(Bad(0), &none)
    );
    assert!(
        enc(Bad(1), &none).unwrap_err().contains("at: 8"),
        "{:?}",
        enc(Bad(1), &none)
    );
}

// ------------------------------------------------------------------ item 3 --

/// More distinct texts than the bound: every one still encodes correctly, the first ones (now
/// cached) and the later ones (not inserted) alike, on repeated calls.
#[test]
fn past_the_bound_texts_still_encode() {
    let none = ThreadNames::new();
    const N: u64 = (1 << 16) + 5_000;
    let want = |i: u64| format!("{{\"t\":\"Mk\",\"f\":[{},{i}]}}", 777_000_000 + i);
    for i in 0..N {
        assert_eq!(
            enc(Mk(777_000_000 + i, i), &none).unwrap(),
            want(i),
            "first pass {i}"
        );
    }
    for i in [0, 1, 65_535, 65_536, 65_537, N - 1] {
        for _ in 0..2 {
            assert_eq!(
                enc(Mk(777_000_000 + i, i), &none).unwrap(),
                want(i),
                "again {i}"
            );
        }
    }
    // Errors and thread renderings past the bound.
    let e1 = enc(Bad(0), &none);
    assert_eq!(e1, enc(Bad(0), &none));
    let t = construct_thread_id(3);
    let n = names(&[(3, ThreadName::Named("carol".into()))]);
    assert!(enc(Msg::Owner(t), &n).unwrap().contains("\"carol\""));
}

// ------------------------------------------------------------------ item 4 --

/// The payload-thread refusal with the value's text already cached by a valid run.
#[test]
fn payload_refusal_unchanged_on_a_cache_hit() {
    let d = scratch("payload");
    // The reference: the refusing run alone, on a fresh thread (a cache miss).
    let out = d.join("ref");
    let reference = std::thread::spawn(move || {
        export_text(&cc(&["v"], &[], 1), owner_program("eve"), &out).unwrap_err()
    })
    .join()
    .unwrap();
    assert!(reference.contains("payload-nameable"), "{reference}");
    // Here: a valid run first (the text `Owner(ThreadId { opaque_id: 1 })` cached), then the
    // refusing one.
    let ok = export_text(
        &cc(&["v"], &["eve"], 1),
        owner_program("eve"),
        &d.join("ok"),
    );
    assert!(ok.is_ok(), "{ok:?}");
    let hit = export_text(&cc(&["v"], &[], 1), owner_program("eve"), &d.join("bad"));
    let hit = hit.unwrap_err();
    assert_eq!(
        hit.replace(&d.join("bad").display().to_string(), "P"),
        reference.replace(&d.join("ref").display().to_string(), "P")
    );
    assert!(!d.join("bad").exists(), "a refused export wrote its file");
}

// ------------------------------------------------------------------ item 5 --

/// `v` sends itself 9 values, each drawn among recurring texts: many hits per run.
fn recurring() {
    named("v", || {
        let me = crate::thread::current().id();
        for i in 0..9u32 {
            let m = if crate::nondet() {
                Msg::Pair(i % 3, vec![1, 2, 3])
            } else {
                Msg::Unit
            };
            crate::send_msg(me, m);
        }
    })
    .join()
    .unwrap();
}

#[test]
fn partitioned_equals_sequential() {
    let d = scratch("par");
    let seq = d.join("seq");
    export_with(
        &cc(&["v"], &[], 1),
        recurring,
        &header("dc"),
        &seq,
        ExportSeams::default(),
    )
    .unwrap();
    let s = std::fs::read(&seq).unwrap();
    assert_eq!(
        s.iter().filter(|&&b| b == b'\n').count(),
        1 + 512,
        "hand-derived: 2^9 lines"
    );
    for n in [2usize, 4, 8] {
        for round in 0..2 {
            let p = d.join(format!("p{n}-{round}"));
            export_partitioned_with(
                &cc(&["v"], &[], n),
                recurring,
                &header("dc"),
                &p,
                ExportPSeams::default(),
            )
            .unwrap_or_else(|e| panic!("n={n}: {e}"));
            assert_eq!(std::fs::read(&p).unwrap(), s, "n={n} round {round}");
        }
    }
    // Sequential again on this thread (warm cache): same bytes.
    let again = d.join("seq2");
    export_with(
        &cc(&["v"], &[], 1),
        recurring,
        &header("dc"),
        &again,
        ExportSeams::default(),
    )
    .unwrap();
    assert_eq!(std::fs::read(&again).unwrap(), s);
}

// ----------------------------------------------------- the bounds, observed --
//
// Through the test-only probe `dbg_cache_probe(text) -> (entries on this thread, held)`. The
// bounds as documented: at most 65536 entries (`DBG_CACHE_ENTRIES`), texts of at most 1024
// bytes (`DBG_CACHE_TEXT`). Each scenario runs on a thread of its own, so the counts start at 0.

use crate::conformance::interchange::dbg_cache_probe;

const ENTRIES: usize = 1 << 16;
const TEXT: usize = 1 << 10;

/// A value whose `Debug` text is `S("…")`: 5 bytes around the string.
#[derive(Clone, Debug, PartialEq)]
struct S(String);

fn on_fresh_thread<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::spawn(f).join().unwrap()
}

fn mk_text(a: u64, b: u64) -> String {
    format!("{:?}", Mk(a, b))
}

/// (a) Entries grow by exactly the new complete parses: one per new text, none for a repeat.
#[test]
fn entries_grow_by_the_new_complete_parses() {
    on_fresh_thread(|| {
        let none = ThreadNames::new();
        assert_eq!(dbg_cache_probe("").0, 0, "a fresh thread starts empty");
        for k in 0..100u64 {
            assert!(!dbg_cache_probe(&mk_text(k, 1)).1);
            enc(Mk(k, 1), &none).unwrap();
            assert_eq!(
                dbg_cache_probe(&mk_text(k, 1)),
                (k as usize + 1, true),
                "after text {k}"
            );
            // A repeat adds nothing.
            enc(Mk(k, 1), &none).unwrap();
            assert_eq!(
                dbg_cache_probe("").0,
                k as usize + 1,
                "after the repeat of {k}"
            );
        }
        // A thread id value: its text is held, whatever names render it.
        let t = construct_thread_id(1);
        let text = format!("{:?}", Msg::Owner(t));
        enc(Msg::Owner(t), &names(&[(1, ThreadName::Named("a".into()))])).unwrap();
        assert_eq!(dbg_cache_probe(&text), (101, true));
        enc(Msg::Owner(t), &names(&[(1, ThreadName::Named("b".into()))])).unwrap();
        assert_eq!(dbg_cache_probe("").0, 101);
    });
}

/// (b) At saturation: exactly 65536 entries, and later new texts are not held (but encode).
#[test]
fn saturation_holds_exactly_the_bound() {
    on_fresh_thread(|| {
        let none = ThreadNames::new();
        for i in 0..ENTRIES as u64 {
            enc(Mk(i, 2), &none).unwrap();
        }
        assert_eq!(
            dbg_cache_probe(&mk_text(ENTRIES as u64 - 1, 2)),
            (ENTRIES, true)
        );
        for i in ENTRIES as u64..ENTRIES as u64 + 100 {
            let want = format!("{{\"t\":\"Mk\",\"f\":[{i},2]}}");
            assert_eq!(enc(Mk(i, 2), &none).unwrap(), want);
            assert_eq!(enc(Mk(i, 2), &none).unwrap(), want);
            assert_eq!(
                dbg_cache_probe(&mk_text(i, 2)),
                (ENTRIES, false),
                "text {i} past the bound"
            );
        }
        // The early ones are still held and still encode.
        assert_eq!(dbg_cache_probe(&mk_text(0, 2)), (ENTRIES, true));
        assert_eq!(enc(Mk(0, 2), &none).unwrap(), "{\"t\":\"Mk\",\"f\":[0,2]}");
    });
}

/// (c) A text of exactly 1024 bytes is held; 1025 is not; both encode correctly.
#[test]
fn text_length_bound_is_1024_bytes() {
    on_fresh_thread(|| {
        let none = ThreadNames::new();
        for (len, held) in [
            (TEXT - 1, true),
            (TEXT, true),
            (TEXT + 1, false),
            (4 * TEXT, false),
        ] {
            let body = "a".repeat(len - 5);
            let v = S(body.clone());
            let text = format!("{v:?}");
            assert_eq!(text.len(), len, "the Debug text's length");
            let before = dbg_cache_probe("").0;
            let want = format!("{{\"t\":\"S\",\"f\":[\"{body}\"]}}");
            assert_eq!(enc(v.clone(), &none).unwrap(), want, "{len}");
            assert_eq!(enc(v, &none).unwrap(), want, "{len} again");
            assert_eq!(
                dbg_cache_probe(&text),
                (before + held as usize, held),
                "{len} bytes"
            );
        }
    });
}

/// (d) Failed and partial parses are never held, nor counted.
#[test]
fn failed_and_partial_parses_are_never_held() {
    on_fresh_thread(|| {
        let none = ThreadNames::new();
        for _ in 0..3 {
            assert!(enc(Bad(0), &none).is_err());
            assert!(enc(Bad(1), &none).is_err());
        }
        assert_eq!(dbg_cache_probe("@@"), (0, false));
        assert_eq!(dbg_cache_probe("Mk(1, 2) junk"), (0, false));
        // The valid prefix is held only once encoded on its own.
        assert_eq!(dbg_cache_probe("Mk(1, 2)"), (0, false));
        enc(Mk(1, 2), &none).unwrap();
        assert_eq!(dbg_cache_probe("Mk(1, 2)"), (1, true));
        assert!(
            enc(Bad(1), &none).is_err(),
            "the partial parse still refuses after its prefix is held"
        );
        assert_eq!(dbg_cache_probe("Mk(1, 2) junk"), (1, false));
    });
}
