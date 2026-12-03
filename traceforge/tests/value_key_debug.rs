//! The opt-in rendering key, tested through the public API.
//! Default: a value whose type is neither in the fixed hasher set nor registered keeps the
//! constant key (one chain per shape: a bucket scan). After `value_key_by_rendering()` such a
//! value is keyed by its `{:?}` rendering parsed by G1's grammar (a set's elements in sorted order
//! of their hashes); a rendering the grammar refuses (a float, a hand-written `Debug` outside it)
//! keeps the constant; a registered type keeps its `Hash`. Expectations from `sig.rs` and
//! `interchange::rendering_key`, not from runs.
//!
//! The switch and the registry are process-global and fixed at the first value key, so every
//! scenario runs in a fresh child process of this test binary (`child_entry`, selected by
//! `VK_CASE`), as in `value_hash_register.rs`.
//!
//! Observables: export file bytes; the verdict; `sig_tests` (signature comparisons) and
//! `signatures` of the partitioned engines, whose worker tables chain signatures by the key.

use std::collections::HashSet;
use std::hash::Hash;
use std::path::{Path, PathBuf};
use std::process::Command;

use traceforge::conformance::{
    export, register_value_hash, value_key_by_rendering, verify, ConfBuilder, ConfConfig,
    ConfVerdict, Engine, ExportHeader,
};
use traceforge::{Config, Nondet};

// ----------------------------------------------------------------- types --

/// A program message enum outside the fixed set (derive Hash agrees with derive ==).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Op {
    Put(u32),
    Get(Option<u16>),
    Named(String),
    Stop,
}

/// Compared by value, rendered `*` (outside the grammar): the constant key for every value, as a
/// baseline.
#[derive(Clone, PartialEq)]
struct Blur(u32);
impl std::fmt::Debug for Blur {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("*")
    }
}

#[derive(Clone, Debug, PartialEq)]
enum F {
    V(f64),
}

/// `Op` values behind a constant rendering (`Hidden(0)`, parsed by the grammar) with a real
/// `Hash`: the rendering key cannot split them, the registered hash can.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Hidden(Op);
impl std::fmt::Debug for Hidden {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Hidden(0)")
    }
}

/// The documented limit: `PathBuf`'s `==` compares components (`a/b == a//b`), its `Debug`
/// prints the text.
#[derive(Clone, Debug, PartialEq)]
struct PathMsg(std::path::PathBuf);

fn op_of(i: u32) -> Op {
    match i % 4 {
        0 => Op::Put(i),
        1 => Op::Get(Some(i as u16)),
        2 => Op::Named(format!("n{i}")),
        _ if i == 3 => Op::Stop,
        _ => Op::Put(1000 + i),
    }
}

const N: u32 = 16;

fn named<F: FnOnce() + Send + 'static>(name: &str, f: F) -> traceforge::thread::JoinHandle<()> {
    traceforge::thread::Builder::new()
        .name(name.to_owned())
        .spawn(f)
        .unwrap()
}

/// `a` picks two of `n` values and sends them to `b`, which receives both: one shape, `n * n`
/// executions, `n * n` distinct signatures when the values are pairwise unequal.
fn program<T, M>(n: u32, make: M) -> impl Fn() + Send + Sync + 'static
where
    T: traceforge::msg::Message + Clone + 'static,
    M: Fn(u32) -> T + Send + Sync + Copy + 'static,
{
    move || {
        let b = named("b", move || {
            let _: T = traceforge::recv_msg_block();
            let _: T = traceforge::recv_msg_block();
        });
        let tb = b.thread().id();
        let a = named("a", move || {
            let i = (0..n as usize).nondet() as u32;
            let j = (0..n as usize).nondet() as u32;
            traceforge::send_msg(tb, make(i));
            traceforge::send_msg(tb, make(j));
        });
        a.join().unwrap();
        b.join().unwrap();
    }
}

/// A set of 64 elements built in increasing or decreasing order (equal sets; each instance has
/// its own random hasher state, so their renderings' element orders differ).
fn set_of(rev: u32) -> HashSet<u32> {
    if rev == 0 {
        (0..64).collect()
    } else {
        (0..64).rev().collect()
    }
}

fn cc(engine: Option<Engine>) -> ConfConfig {
    let mut b = ConfBuilder::new()
        .config(Config::builder().with_verbose(0).with_seed(1).build())
        .visible_threads(["a", "b"]);
    if let Some(e) = engine {
        b = b.engine(e).threads(1);
    }
    b.build().expect("valuekey: configuration")
}

// ----------------------------------------------------------------- child --

fn run_export(prog: &str, out: &Path) -> String {
    let header = ExportHeader {
        program: "vk".into(),
        size: prog.into(),
    };
    let r = match prog {
        "Op" => export(&cc(None), program(N, op_of), &header, out),
        p => panic!("valuekey: program {p}"),
    };
    let s = r.unwrap_or_else(|e| panic!("valuekey: export {prog}: {e:?}"));
    format!(
        "lines={} orders_held={} spec_graphs={}",
        s.lines, s.orders_held, s.spec_graphs
    )
}

/// `spec_impl` names the two programs, `spec/impl`.
fn run_verify(spec_impl: &str, engine: &str) -> String {
    let e = match engine {
        "cfirstp" => Engine::CFirstP,
        "sverifyp" => Engine::SverifyP,
        e => panic!("valuekey: engine {e}"),
    };
    let r = match spec_impl {
        "Op/Op" => verify(cc(Some(e)), program(N, op_of), program(N, op_of)),
        "Blur/Blur" => verify(cc(Some(e)), program(N, Blur), program(N, Blur)),
        // spec sends +0.0 (and 1.0), impl -0.0 (and 1.0): `==` values.
        "zero/negzero" => verify(
            cc(Some(e)),
            program(2, |i| F::V(if i == 0 { 0.0 } else { 1.0 })),
            program(2, |i| F::V(if i == 0 { -0.0 } else { 1.0 })),
        ),
        // floats are refused by the grammar: 0.05 and -0.05 share the constant key, unequal.
        "coll/coll" => verify(
            cc(Some(e)),
            program(2, |i| F::V(if i == 0 { 0.05 } else { -0.05 })),
            program(2, |i| F::V(if i == 0 { 0.05 } else { -0.05 })),
        ),
        // the same shape (also the constant key: every float value collides)
        "nocoll/nocoll" => verify(
            cc(Some(e)),
            program(2, |i| F::V(if i == 0 { 0.05 } else { 0.15 })),
            program(2, |i| F::V(if i == 0 { 0.05 } else { 0.15 })),
        ),
        // the implementation sends -0.05 where the specification sends -0.15: a violation that
        // the collision with 0.05 must not hide.
        "coll/collbad" => verify(
            cc(Some(e)),
            program(2, |i| F::V(if i == 0 { 0.05 } else { -0.15 })),
            program(2, |i| F::V(if i == 0 { 0.05 } else { -0.05 })),
        ),
        // equal sets, built in different orders on the two sides.
        "set/setrev" => verify(cc(Some(e)), program(1, set_of), program(1, |_| set_of(1))),
        "Hidden/Hidden" => verify(
            cc(Some(e)),
            program(N, |i| Hidden(op_of(i))),
            program(N, |i| Hidden(op_of(i))),
        ),
        // equal paths written differently on the two sides
        "path/pathdbl" => verify(
            cc(Some(e)),
            program(1, |_| PathMsg("a/b".into())),
            program(1, |_| PathMsg("a//b".into())),
        ),
        p => panic!("valuekey: programs {p}"),
    };
    let v = r.unwrap_or_else(|err| panic!("valuekey: verify {spec_impl}: {err:?}"));
    let verdict = match &v {
        ConfVerdict::Conforms(_) => "conforms",
        ConfVerdict::Reported(_) => "reported",
        ConfVerdict::Inconclusive(_) => "inconclusive",
    };
    let o = v.outcome();
    let (sig_tests, extra) = match e {
        Engine::CFirstP => {
            let c = o.cfirst_p_counters().expect("valuekey: counters");
            (c.sig_tests, String::new())
        }
        _ => {
            let c = o.sverify_p_counters().expect("valuekey: counters");
            (c.sig_tests, format!(" signatures={}", c.signatures))
        }
    };
    format!(
        "verdict={verdict} reports={} executions={} sig_tests={sig_tests}{extra}",
        o.report_count(),
        o.counters().executions
    )
}

fn register(which: &str) {
    match which {
        "none" => {}
        "Op" => register_value_hash::<Op>(),
        "Hidden" => register_value_hash::<Hidden>(),
        w => panic!("valuekey: register {w}"),
    }
}

/// `on`: `value_key_by_rendering()` before anything else; `off`: not called.
fn switch(which: &str) {
    match which {
        "on" => value_key_by_rendering(),
        "off" => {}
        w => panic!("valuekey: switch {w}"),
    }
}

/// Runs in a child process only.
#[test]
fn child_entry() {
    let Ok(case) = std::env::var("VK_CASE") else {
        return;
    };
    let out = PathBuf::from(std::env::var("VK_OUT").unwrap());
    let parts: Vec<&str> = case.split(':').collect();
    let text = match parts.as_slice() {
        // export:<switch>:<register>:<program>
        ["export", sw, reg, prog] => {
            switch(sw);
            register(reg);
            run_export(prog, &out.with_extension("jsonl"))
        }
        // verify:<switch>:<register>:<programs>:<engine>
        ["verify", sw, reg, progs, engine] => {
            switch(sw);
            register(reg);
            run_verify(progs, engine)
        }
        // late: an export (value keys computed), then the switch.
        ["late"] => {
            let mut t = run_export("Op", &out.with_extension("jsonl"));
            match std::panic::catch_unwind(value_key_by_rendering) {
                Ok(()) => t.push_str("\nlate=ok"),
                Err(e) => {
                    let m = e
                        .downcast_ref::<String>()
                        .cloned()
                        .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                        .unwrap_or_default();
                    t.push_str(&format!("\nlate=panic:{m}"));
                }
            }
            t
        }
        c => panic!("valuekey: case {c:?}"),
    };
    std::fs::write(&out, text).unwrap();
}

// ---------------------------------------------------------------- parent --

fn scratch(tag: &str) -> PathBuf {
    let base = std::env::var_os("TMPDIR")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let p = base.join(format!("tf-valuekey-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

fn child(dir: &Path, name: &str, case: &str) -> String {
    let out = dir.join(name);
    let o = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "child_entry", "--nocapture", "--test-threads=1"])
        .env("VK_CASE", case)
        .env("VK_OUT", &out)
        .output()
        .unwrap();
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    println!("child {case}: success={} text={text:?}", o.status.success());
    assert!(
        o.status.success(),
        "valuekey: child {case} failed: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    text
}

fn field(text: &str, key: &str) -> usize {
    text.split_whitespace()
        .find_map(|w| w.strip_prefix(&format!("{key}=")))
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("valuekey: no {key} in {text:?}"))
}

fn verdict(text: &str) -> &str {
    text.split_whitespace()
        .next()
        .unwrap()
        .strip_prefix("verdict=")
        .unwrap()
}

/// An unregistered message enum exported without the switch, with it, and with it and the type
/// registered: the same bytes, `N * N` lines (the key only selects chains).
#[test]
fn export_bytes_identical_with_and_without_the_switch() {
    let dir = scratch("export");
    let t0 = child(&dir, "off", "export:off:none:Op");
    let t1 = child(&dir, "on", "export:on:none:Op");
    let t2 = child(&dir, "onreg", "export:on:Op:Op");
    let t3 = child(&dir, "offreg", "export:off:Op:Op");
    let n = (N * N) as usize;
    assert_eq!(t0, format!("lines={n} orders_held={n} spec_graphs={n}"));
    for t in [&t1, &t2, &t3] {
        assert_eq!(t, &t0);
    }
    let read = |name: &str| std::fs::read(dir.join(name).with_extension("jsonl")).unwrap();
    for other in ["on", "onreg", "offreg"] {
        assert!(
            read("off") == read(other),
            "valuekey: the export differs: off vs {other}"
        );
    }
}

/// The switch splits the chains as the registered `Hash` does; without it an unregistered `Op`
/// keeps the bucket scan (at least quadratic comparisons, the pre-item-2 count); a type whose
/// renderings are all refused keeps the scan with the switch on.
#[test]
fn the_switch_splits_the_chains() {
    let dir = scratch("split");
    let signatures = (N * N) as usize;
    let quadratic = signatures * (signatures - 1) / 2;
    for engine in ["cfirstp", "sverifyp"] {
        let run = |name: &str, case: &str| {
            let t = child(
                &dir,
                &format!("{engine}-{name}"),
                &format!("{case}:{engine}"),
            );
            assert_eq!(verdict(&t), "conforms", "{t}");
            field(&t, "sig_tests")
        };
        let off = run("off", "verify:off:none:Op/Op");
        let on = run("on", "verify:on:none:Op/Op");
        let reg = run("reg", "verify:off:Op:Op/Op");
        let blur = run("blur", "verify:on:none:Blur/Blur");
        println!(
            "valuekey: {engine}: sig_tests off={off} on={on} registered={reg} blur(on)={blur}"
        );
        assert!(off >= quadratic, "valuekey: {engine}: off={off}");
        assert_eq!(
            on, reg,
            "valuekey: {engine}: the switch and the registration differ"
        );
        assert!(on <= 4 * signatures, "valuekey: {engine}: on={on}");
        assert!(blur >= quadratic, "valuekey: {engine}: blur={blur}");
    }
}

/// With the switch on, a registered type is keyed by its `Hash`, not its rendering: `Hidden`
/// renders every value alike (one chain under the rendering key), its `Hash` splits them.
#[test]
fn a_registered_type_keeps_its_hash_with_the_switch_on() {
    let dir = scratch("hidden");
    let signatures = (N * N) as usize;
    for engine in ["cfirstp", "sverifyp"] {
        let plain = child(
            &dir,
            &format!("{engine}-p"),
            &format!("verify:on:none:Hidden/Hidden:{engine}"),
        );
        let reg = child(
            &dir,
            &format!("{engine}-r"),
            &format!("verify:on:Hidden:Hidden/Hidden:{engine}"),
        );
        let (sp, sr) = (field(&plain, "sig_tests"), field(&reg, "sig_tests"));
        println!("valuekey: {engine}: Hidden sig_tests rendering={sp} registered={sr}");
        assert!(
            sp >= signatures * (signatures - 1) / 2,
            "valuekey: {engine}: {sp}"
        );
        assert!(sr <= 4 * signatures, "valuekey: {engine}: {sr}");
    }
}

/// The switch after the first value key panics, as a late registration does.
#[test]
fn the_switch_after_the_first_value_key_panics() {
    let dir = scratch("late");
    let t = child(&dir, "late", "late");
    assert!(
        t.contains("late=panic:conformance: value_key_by_rendering after the first value key"),
        "{t}"
    );
}

/// `0.0 == -0.0`: the implementation's `-0.0` lines must find the specification's `0.0` lines
/// (floats keep the constant key: the grammar refuses them), with the switch on and off.
#[test]
fn negative_zero_conforms_to_zero() {
    let dir = scratch("zero");
    for sw in ["on", "off"] {
        for engine in ["cfirstp", "sverifyp"] {
            let t = child(
                &dir,
                &format!("{sw}-{engine}"),
                &format!("verify:{sw}:none:zero/negzero:{engine}"),
            );
            assert_eq!(verdict(&t), "conforms", "valuekey: {sw} {engine}: {t}");
            assert_eq!(field(&t, "reports"), 0);
        }
    }
}

/// Float values share the constant key: their signatures are still distinct (4 of 4), the pair
/// conforms to itself, and a violation among colliding values is still reported.
#[test]
fn collisions_are_harmless() {
    let dir = scratch("coll");
    for engine in ["cfirstp", "sverifyp"] {
        let c = child(
            &dir,
            &format!("{engine}-c"),
            &format!("verify:on:none:coll/coll:{engine}"),
        );
        let n = child(
            &dir,
            &format!("{engine}-n"),
            &format!("verify:on:none:nocoll/nocoll:{engine}"),
        );
        let bad = child(
            &dir,
            &format!("{engine}-b"),
            &format!("verify:on:none:coll/collbad:{engine}"),
        );
        assert_eq!(verdict(&c), "conforms", "{c}");
        assert_eq!(verdict(&n), "conforms", "{n}");
        assert_eq!(verdict(&bad), "reported", "valuekey: {engine}: {bad}");
        if engine == "sverifyp" {
            assert_eq!(field(&c, "signatures"), 4, "{c}");
            assert_eq!(field(&c, "signatures"), field(&n, "signatures"));
        }
    }
}

/// Equal `HashSet`s whose renderings list the elements in different orders conform, with the
/// switch on (one key: the elements' hashes sorted) and off (the constant).
#[test]
fn equal_hash_sets_conform() {
    let dir = scratch("set");
    for sw in ["on", "off"] {
        for engine in ["cfirstp", "sverifyp"] {
            let t = child(
                &dir,
                &format!("{sw}-{engine}"),
                &format!("verify:{sw}:none:set/setrev:{engine}"),
            );
            assert_eq!(verdict(&t), "conforms", "valuekey: {sw} {engine}: {t}");
        }
    }
}

/// The documented limit, end to end: equal `PathBuf`s written `a/b` and `a//b` conform with the
/// switch off; on, they get different keys, so the stateful partitioned engine's lookup misses
/// the specification's signature and reports (a false report, as the switch's documentation
/// warns). The complete-first engine's outcome is recorded, not asserted.
#[test]
fn path_buf_documented_limit() {
    let dir = scratch("path");
    for engine in ["cfirstp", "sverifyp"] {
        let off = child(
            &dir,
            &format!("off-{engine}"),
            &format!("verify:off:none:path/pathdbl:{engine}"),
        );
        assert_eq!(verdict(&off), "conforms", "valuekey: off {engine}: {off}");
        let on = child(
            &dir,
            &format!("on-{engine}"),
            &format!("verify:on:none:path/pathdbl:{engine}"),
        );
        println!("valuekey: PathBuf on {engine}: {on}");
        if engine == "sverifyp" {
            assert_eq!(verdict(&on), "reported", "valuekey: on {engine}: {on}");
        }
    }
}
