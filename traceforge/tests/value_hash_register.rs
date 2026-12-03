//! `conformance::register_value_hash` (feat/e5-valuehash), tested from its contract.
//!
//! The registry is process-global and fixed at the first value key, so every scenario runs in
//! a fresh child process of this test binary (`child_entry`, selected by `VH_CASE`); the parent
//! tests compare the children's outputs. A child registers (or not) before anything else.
//!
//! Observables: an export file's bytes (`conformance::export`), and `sig_tests` of the
//! complete-first and stateful partitioned engines (`cfirst_p_counters`,
//! `sverify_p_counters`), whose worker signature tables chain signatures by the value key.
//! The export index's own `CompactStats::sig_tests` is crate-private and not observed here.

use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

use traceforge::conformance::{
    export, register_value_hash, verify, ConfBuilder, ConfConfig, ConfVerdict, Engine, ExportHeader,
};
use traceforge::{Config, Nondet};

// ----------------------------------------------------------------- types --

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    K(u8),
    Named(String),
}

/// A program message type outside the fixed set (derive Hash agrees with derive ==).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Op {
    Put(Key, u32),
    Get(Option<u16>),
    Batch(Vec<Key>),
    Stop,
}

/// `==` always true; a constant hash (consistent with `==`).
#[derive(Clone, Debug)]
#[allow(dead_code)]
struct AllEq(u32);
impl PartialEq for AllEq {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Hash for AllEq {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// Misuse: `==` always true, but the hash separates equal values.
#[derive(Clone, Debug)]
struct BadEq(u32);
impl PartialEq for BadEq {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Hash for BadEq {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.hash(h);
    }
}

/// The `i`-th of `N` pairwise unequal `Op` values.
fn op_of(i: u32) -> Op {
    match i % 4 {
        0 => Op::Put(Key::K((i / 4) as u8), i),
        1 => Op::Get(Some(i as u16)),
        2 => Op::Batch(vec![Key::Named(format!("n{i}")), Key::K(1)]),
        _ if i == 3 => Op::Stop,
        _ => Op::Put(Key::Named(format!("p{i}")), 0),
    }
}

const N: u32 = 32;

fn named<F: FnOnce() + Send + 'static>(name: &str, f: F) -> traceforge::thread::JoinHandle<()> {
    traceforge::thread::Builder::new()
        .name(name.to_owned())
        .spawn(f)
        .unwrap()
}

/// `a` picks two of `N` values of `T` and sends them to `b`, which receives both. One shape,
/// `N * N` executions, `N * N` distinct signatures when `T`'s values are pairwise unequal.
fn program<T, F>(make: F) -> impl Fn() + Send + Sync + 'static
where
    T: traceforge::msg::Message + Clone + 'static,
    F: Fn(u32) -> T + Send + Sync + Copy + 'static,
{
    move || {
        let b = named("b", move || {
            let _: T = traceforge::recv_msg_block();
            let _: T = traceforge::recv_msg_block();
        });
        let tb = b.thread().id();
        let a = named("a", move || {
            let i = (0..N as usize).nondet() as u32;
            let j = (0..N as usize).nondet() as u32;
            traceforge::send_msg(tb, make(i));
            traceforge::send_msg(tb, make(j));
        });
        a.join().unwrap();
        b.join().unwrap();
    }
}

fn cc(engine: Option<Engine>) -> ConfConfig {
    let mut b = ConfBuilder::new()
        .config(Config::builder().with_verbose(0).with_seed(1).build())
        .visible_threads(["a", "b"]);
    if let Some(e) = engine {
        b = b.engine(e).threads(1);
    }
    b.build().expect("valuehash: configuration")
}

// ----------------------------------------------------------------- child --

fn register(which: &str) {
    match which {
        "none" => {}
        "Op" => register_value_hash::<Op>(),
        "AllEq" => register_value_hash::<AllEq>(),
        "BadEq" => register_value_hash::<BadEq>(),
        "u32" => register_value_hash::<u32>(),
        "Op2" => {
            register_value_hash::<Op>();
            register_value_hash::<Op>();
        }
        w => panic!("valuehash: register {w}"),
    }
}

fn run_export(prog: &str, out: &Path) -> String {
    let header = ExportHeader {
        program: "vh".into(),
        size: prog.into(),
    };
    let cc = cc(None);
    let r = match prog {
        "Op" => export(&cc, program(op_of), &header, out),
        "AllEq" => export(&cc, program(AllEq), &header, out),
        "BadEq" => export(&cc, program(BadEq), &header, out),
        "u32" => export(&cc, program(|i| i), &header, out),
        p => panic!("valuehash: program {p}"),
    };
    let s = r.unwrap_or_else(|e| panic!("valuehash: export {prog}: {e:?}"));
    format!(
        "lines={} orders_held={} spec_graphs={}",
        s.lines, s.orders_held, s.spec_graphs
    )
}

fn run_verify(prog: &str, engine: &str) -> String {
    let e = match engine {
        "cfirstp" => Engine::CFirstP,
        "sverifyp" => Engine::SverifyP,
        e => panic!("valuehash: engine {e}"),
    };
    let r = match prog {
        "Op" => verify(cc(Some(e)), program(op_of), program(op_of)),
        "AllEq" => verify(cc(Some(e)), program(AllEq), program(AllEq)),
        "BadEq" => verify(cc(Some(e)), program(BadEq), program(BadEq)),
        "u32" => verify(cc(Some(e)), program(|i| i), program(|i| i)),
        p => panic!("valuehash: program {p}"),
    };
    let v = r.unwrap_or_else(|err| panic!("valuehash: verify {prog}: {err:?}"));
    let verdict = match &v {
        ConfVerdict::Conforms(_) => "conforms",
        ConfVerdict::Reported(_) => "reported",
        ConfVerdict::Inconclusive(_) => "inconclusive",
    };
    let o = v.outcome();
    let (sig_tests, extra) = match e {
        Engine::CFirstP => {
            let c = o.cfirst_p_counters().expect("valuehash: cfirst_p counters");
            (
                c.sig_tests,
                format!("signature_syncs={}", c.signature_syncs),
            )
        }
        _ => {
            let c = o
                .sverify_p_counters()
                .expect("valuehash: sverify_p counters");
            (
                c.sig_tests,
                format!("signatures={} lookups={}", c.signatures, c.lookups),
            )
        }
    };
    format!(
        "verdict={verdict} reports={} executions={} sig_tests={sig_tests} {extra}",
        o.report_count(),
        o.counters().executions
    )
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() {
        s.clone()
    } else if let Some(s) = e.downcast_ref::<&str>() {
        (*s).to_owned()
    } else {
        "<non-string panic>".to_owned()
    }
}

/// Runs in a child process only.
#[test]
fn child_entry() {
    let Ok(case) = std::env::var("VH_CASE") else {
        return;
    };
    let out = PathBuf::from(std::env::var("VH_OUT").unwrap());
    let parts: Vec<&str> = case.split(':').collect();
    let text = match parts.as_slice() {
        // export:<register>:<program>  (the export file is VH_OUT.jsonl)
        ["export", reg, prog] => {
            register(reg);
            run_export(prog, &out.with_extension("jsonl"))
        }
        // verify:<register>:<program>:<engine>
        ["verify", reg, prog, engine] => {
            register(reg);
            run_verify(prog, engine)
        }
        // late: an export (value keys computed), then two registrations.
        ["late"] => {
            let mut t = run_export("Op", &out.with_extension("jsonl"));
            for k in 0..2 {
                let r = std::panic::catch_unwind(register_value_hash::<AllEq>);
                match r {
                    Ok(()) => t.push_str(&format!("\nlate{k}=ok")),
                    Err(e) => t.push_str(&format!("\nlate{k}=panic:{}", panic_text(e))),
                }
            }
            t
        }
        // race:<spacing_us>: registrations racing the first value key.
        ["race", spacing] => race_child(spacing.parse().unwrap()),
        c => panic!("valuehash: case {c:?}"),
    };
    std::fs::write(&out, text).unwrap();
}

// ---------------------------------------------------------------- parent --

fn scratch(tag: &str) -> PathBuf {
    let base = std::env::var_os("TMPDIR")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let p = base.join(format!("tf-valuehash-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

/// Runs `case` in a fresh child process; (the child's text, its stderr, its success).
fn child(dir: &Path, name: &str, case: &str) -> (String, String, bool) {
    let out = dir.join(name);
    let o = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "child_entry", "--nocapture", "--test-threads=1"])
        .env("VH_CASE", case)
        .env("VH_OUT", &out)
        .output()
        .unwrap();
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    let err = String::from_utf8_lossy(&o.stderr).into_owned();
    println!("child {case}: success={} text={text:?}", o.status.success());
    (text, err, o.status.success())
}

fn export_child(dir: &Path, name: &str, reg: &str, prog: &str) -> (String, Vec<u8>) {
    let (text, err, ok) = child(dir, name, &format!("export:{reg}:{prog}"));
    assert!(ok, "valuehash: export child {reg}:{prog} failed: {err}");
    let bytes = std::fs::read(dir.join(name).with_extension("jsonl")).unwrap();
    (text, bytes)
}

fn sig_tests_of(text: &str) -> usize {
    text.split_whitespace()
        .find_map(|w| w.strip_prefix("sig_tests="))
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("valuehash: no sig_tests in {text:?}"))
}

/// (a) An enum program exported with `Op` registered is byte for byte the export without
/// registration; registering twice is the same. `N * N` distinct lines.
#[test]
fn a_enum_export_bytes_unchanged() {
    let dir = scratch("a");
    let (t0, plain) = export_child(&dir, "plain", "none", "Op");
    let (t1, reg) = export_child(&dir, "reg", "Op", "Op");
    let (t2, twice) = export_child(&dir, "twice", "Op2", "Op");
    assert_eq!(
        t0,
        format!(
            "lines={} orders_held={} spec_graphs={}",
            N * N,
            N * N,
            N * N
        )
    );
    assert_eq!(t0, t1);
    assert_eq!(t0, t2);
    assert!(
        plain == reg,
        "valuehash: (a) the export changed with Op registered"
    );
    assert!(
        plain == twice,
        "valuehash: (a) the export changed with Op registered twice"
    );
}

/// (c) `==` always true and a constant hash: one signature, the same bytes with and without
/// registration.
#[test]
fn c_always_equal_constant_hash_unchanged() {
    let dir = scratch("c");
    let (t0, plain) = export_child(&dir, "plain", "none", "AllEq");
    let (t1, reg) = export_child(&dir, "reg", "AllEq", "AllEq");
    assert_eq!(t0, format!("lines=1 orders_held=1 spec_graphs={}", N * N));
    assert_eq!(t0, t1);
    assert!(
        plain == reg,
        "valuehash: (c) the export changed with AllEq registered"
    );
}

/// A type of the fixed set (`u32`) registered: the same bytes and the same `sig_tests`.
#[test]
fn fixed_set_type_registration_is_a_no_op() {
    let dir = scratch("fixed");
    let (t0, plain) = export_child(&dir, "plain", "none", "u32");
    let (t1, reg) = export_child(&dir, "reg", "u32", "u32");
    assert_eq!(t0, t1);
    assert!(
        plain == reg,
        "valuehash: a fixed-set type's registration changed the export"
    );
    let (v0, e0, ok0) = child(&dir, "v0", "verify:none:u32:cfirstp");
    let (v1, e1, ok1) = child(&dir, "v1", "verify:u32:u32:cfirstp");
    assert!(ok0 && ok1, "{e0}\n{e1}");
    assert_eq!(v0, v1);
}

/// (b) A registration after the first value key panics, naming the rule. Both late calls.
#[test]
fn b_late_registration_panics() {
    let dir = scratch("b");
    let (text, err, ok) = child(&dir, "late", "late");
    assert!(ok, "valuehash: (b) child failed: {err}");
    let mut lines = text.lines();
    assert!(lines.next().unwrap().starts_with("lines="));
    for k in 0..2 {
        let l = lines.next().unwrap_or_default();
        assert!(
            l.starts_with(&format!("late{k}=panic:")) && l.contains("after the first value key"),
            "valuehash: (b) late call {k}: {l}"
        );
    }
}

/// (e) `sig_tests` drops with `Op` registered (complete-first partitioned engine and the
/// stateful partitioned engine, one thread each); the verdict and the executions are the same.
#[test]
fn e_sig_tests_drop_with_registration() {
    let dir = scratch("e");
    for engine in ["cfirstp", "sverifyp"] {
        let (v0, e0, ok0) = child(
            &dir,
            &format!("{engine}-plain"),
            &format!("verify:none:Op:{engine}"),
        );
        let (v1, e1, ok1) = child(
            &dir,
            &format!("{engine}-reg"),
            &format!("verify:Op:Op:{engine}"),
        );
        assert!(ok0 && ok1, "{e0}\n{e1}");
        let (s0, s1) = (sig_tests_of(&v0), sig_tests_of(&v1));
        println!("valuehash: (e) {engine}: sig_tests {s0} -> {s1}");
        let strip = |t: &str| {
            t.split_whitespace()
                .filter(|w| !w.starts_with("sig_tests="))
                .collect::<Vec<_>>()
                .join(" ")
        };
        assert_eq!(
            strip(&v0),
            strip(&v1),
            "valuehash: (e) {engine}: more than sig_tests changed"
        );
        assert!(v0.starts_with("verdict=conforms reports=0"), "{v0}");
        let signatures = (N * N) as usize;
        // Unregistered: one chain for all N*N signatures, so at least quadratic.
        assert!(
            s0 >= signatures * (signatures - 1) / 2,
            "valuehash: (e) {engine}: s0={s0}"
        );
        // Registered: comparisons per probe stay small (allowing a few collisions).
        assert!(s1 <= 4 * signatures, "valuehash: (e) {engine}: s1={s1}");
    }
}

/// (d) Misuse: a hash that separates equal values. Records what happens; asserts nothing,
/// since the contract gives no outcome for it. Observed (base ce10422 + the change, N = 32):
/// the export grows from 1 line to 1024 lines (one per value, all `==`); the stateful
/// partitioned engine holds 1024 signatures instead of 1 and still conforms; the complete-first
/// partitioned engine panics in `compact.rs` ("admitted a witness the cache holds; the
/// re-probe should have hit").
#[test]
fn d_inconsistent_hash_observed() {
    let dir = scratch("d");
    let (t0, plain) = export_child(&dir, "plain", "none", "BadEq");
    let (t1, reg) = export_child(&dir, "reg", "BadEq", "BadEq");
    println!("valuehash: (d) export unregistered: {t0}");
    println!("valuehash: (d) export registered:   {t1}");
    println!("valuehash: (d) bytes equal: {}", plain == reg);
    for engine in ["cfirstp", "sverifyp"] {
        let (v0, e0, ok0) = child(
            &dir,
            &format!("{engine}-plain"),
            &format!("verify:none:BadEq:{engine}"),
        );
        let (v1, e1, ok1) = child(
            &dir,
            &format!("{engine}-reg"),
            &format!("verify:BadEq:BadEq:{engine}"),
        );
        println!(
            "valuehash: (d) {engine} unregistered ok={ok0}: {v0} {}",
            e0.lines().last().unwrap_or("")
        );
        println!(
            "valuehash: (d) {engine} registered ok={ok1}: {v1} {}",
            e1.lines().last().unwrap_or("")
        );
    }
}

// ------------------------------------------------------------------ race --

/// One distinct program type per `I` (derive Hash agrees with derive ==).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Tag<const I: usize>(u32);

/// Values per `Tag` program in the race check: `M` executions, `M` distinct signatures.
const M: usize = 8;

/// `a` sends one of `M` values of `T` to `b`.
fn tag_program<T, F>(make: F) -> impl Fn() + Send + Sync + 'static
where
    T: traceforge::msg::Message + Clone + 'static,
    F: Fn(u32) -> T + Send + Sync + Copy + 'static,
{
    move || {
        let b = named("b", move || {
            let _: T = traceforge::recv_msg_block();
        });
        let tb = b.thread().id();
        let a = named("a", move || {
            let i = (0..M).nondet() as u32;
            traceforge::send_msg(tb, make(i));
        });
        a.join().unwrap();
        b.join().unwrap();
    }
}

/// `sig_tests` of the stateful partitioned engine (one thread) on `tag_program::<Tag<I>>`:
/// `M` when `Tag<I>` is in the published set (one chain per value), `M (M + 1) / 2` when it is
/// not (one chain for all `M`).
fn tag_sig_tests<const I: usize>() -> usize {
    let v = verify(
        cc(Some(Engine::SverifyP)),
        tag_program(Tag::<I>),
        tag_program(Tag::<I>),
    )
    .unwrap_or_else(|e| panic!("valuehash: race: verify Tag<{I}>: {e:?}"));
    assert!(
        matches!(v, ConfVerdict::Conforms(_)),
        "valuehash: race: Tag<{I}>: {v}"
    );
    v.outcome()
        .sverify_p_counters()
        .expect("valuehash: sverify_p counters")
        .sig_tests
}

struct TagEntry {
    register: fn(),
    sig_tests: fn() -> usize,
}

macro_rules! tag_entries {
    ($($i:literal)*) => {
        [$(TagEntry { register: register_value_hash::<Tag<$i>>, sig_tests: tag_sig_tests::<$i> },)*]
    };
}

const TAGS: [TagEntry; 64] = tag_entries!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63);
const REGISTRARS: usize = 4;

/// Registrar threads register the 64 `Tag` types, one every `spacing_us` microseconds overall
/// (interleaved over 4 threads), starting when the trigger thread is about to export a `u32`
/// program, whose first signature fixes the set. Afterwards every type is checked against the
/// published set. One line per type: `<I> ok|panic <sig_tests> [<panic text>]`.
fn race_child(spacing_us: u64) -> String {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};
    let go = Arc::new(AtomicBool::new(false));
    type Outcomes = Arc<Mutex<Vec<Option<Result<(), String>>>>>;
    let outcomes: Outcomes = Arc::new(Mutex::new(vec![None; TAGS.len()]));
    let registrars: Vec<_> = (0..REGISTRARS)
        .map(|t| {
            let (go, outcomes) = (go.clone(), outcomes.clone());
            std::thread::spawn(move || {
                while !go.load(Ordering::Acquire) {
                    std::hint::spin_loop();
                }
                let start = Instant::now();
                for i in (t..TAGS.len()).step_by(REGISTRARS) {
                    let at = Duration::from_micros(spacing_us * i as u64);
                    while start.elapsed() < at {
                        std::hint::spin_loop();
                    }
                    let r = std::panic::catch_unwind(TAGS[i].register).map_err(panic_text);
                    outcomes.lock().unwrap()[i] = Some(r);
                }
            })
        })
        .collect();
    let out = std::env::temp_dir().join(format!("tf-valuehash-race-{}.jsonl", std::process::id()));
    let header = ExportHeader {
        program: "vh".into(),
        size: "race".into(),
    };
    let trigger = std::thread::spawn({
        let go = go.clone();
        let out = out.clone();
        move || {
            go.store(true, Ordering::Release);
            export(&cc(None), tag_program(|i| i), &header, &out)
                .unwrap_or_else(|e| panic!("valuehash: race: export: {e:?}"));
        }
    });
    trigger.join().unwrap();
    for r in registrars {
        r.join().unwrap();
    }
    let _ = std::fs::remove_file(&out);
    let outcomes = outcomes.lock().unwrap().clone();
    let mut text = String::new();
    for (i, o) in outcomes.into_iter().enumerate() {
        let tests = (TAGS[i].sig_tests)();
        match o.expect("valuehash: race: an outcome per type") {
            Ok(()) => text.push_str(&format!("{i} ok {tests}\n")),
            Err(m) => text.push_str(&format!("{i} panic {tests} {}\n", m.replace('\n', " "))),
        }
    }
    text
}

/// The publication race (reviewer follow-up to the poison/lost-registration findings): for
/// each of many children, every registration that returned normally has its type in the
/// published set (`sig_tests == M`), and every other registration panicked naming the rule and
/// its type is not in the set (`sig_tests == M (M + 1) / 2`). Never a silent loss. The spacing
/// varies per child so that the first value key falls among the registrations; the test also
/// requires that some children saw both outcomes (the boundary was actually crossed).
#[test]
fn race_registration_vs_publication() {
    let dir = scratch("race");
    let spacings: [u64; 10] = [0, 1, 2, 5, 10, 20, 50, 100, 200, 500];
    let rounds = 3;
    let (mut straddled, mut oks, mut panics) = (0, 0, 0);
    for round in 0..rounds {
        for &sp in &spacings {
            let (text, err, ok) = child(&dir, &format!("race-{round}-{sp}"), &format!("race:{sp}"));
            assert!(ok, "valuehash: race child {sp} failed: {err}");
            let (mut o, mut p) = (0, 0);
            for line in text.lines() {
                let f: Vec<&str> = line.splitn(4, ' ').collect();
                let tests: usize = f[2].parse().unwrap();
                match f[1] {
                    "ok" => {
                        o += 1;
                        assert_eq!(tests, M, "valuehash: race: a silent loss: {line}");
                    }
                    "panic" => {
                        p += 1;
                        assert!(
                            f.get(3)
                                .is_some_and(|m| m.contains("after the first value key")),
                            "valuehash: race: {line}"
                        );
                        assert_eq!(
                            tests,
                            M * (M + 1) / 2,
                            "valuehash: race: panicked but in the set: {line}"
                        );
                    }
                    w => panic!("valuehash: race: {w}: {line}"),
                }
            }
            assert_eq!(o + p, TAGS.len());
            println!("valuehash: race spacing={sp}us: {o} ok, {p} panic");
            oks += o;
            panics += p;
            if o > 0 && p > 0 {
                straddled += 1;
            }
        }
    }
    println!(
        "valuehash: race: {straddled} of {} children straddled; {oks} ok, {panics} panic",
        rounds * spacings.len()
    );
    assert!(
        straddled > 0,
        "valuehash: race: no child crossed the boundary; retune the spacing"
    );
}
