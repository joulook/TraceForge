//! Developer tests for land/handout-1215 (white-box part): `Must::split_current_rqueue`
//! (15acf59), the hand-out policy of the partitioned driver (15acf59), and the closing of an
//! execution that ends at the iteration limit (6742965).
//!
//! Every program records what each complete execution observed into a shared vector. A run is
//! judged by the sorted multiset of records together with `(execs, block)`: a revisit lost by a
//! split or a hand-out removes a record, a revisit explored twice duplicates one, and an
//! execution stopped before its first step (the 6742965 defect) turns a record into a blocked
//! execution.
use super::*;
use crate::parallel_verify::{verify_partitioned_rayon_with, PartitionHooks};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

type Records = Arc<Mutex<Vec<Vec<u32>>>>;
type Prog = fn(&Records);

fn config() -> Config {
    Config::builder()
        .with_seed(0)
        .with_cons_type(crate::ConsType::FIFO)
        .build()
}

fn sorted(r: &Records) -> Vec<Vec<u32>> {
    let mut v = r.lock().unwrap().clone();
    v.sort();
    v
}

fn closure(p: Prog, r: &Records) -> impl Fn() + Send + Sync + 'static {
    let r = Arc::clone(r);
    move || p(&r)
}

/// `k` tosses in the main thread: only forward revisits, never a saved state.
fn tosses(k: usize, r: &Records) {
    let v: Vec<u32> = (0..k).map(|_| crate::nondet() as u32).collect();
    r.lock().unwrap().push(v);
}
fn tosses0(r: &Records) {
    tosses(0, r)
}
fn tosses1(r: &Records) {
    tosses(1, r)
}
fn tosses2(r: &Records) {
    tosses(2, r)
}
fn tosses4(r: &Records) {
    tosses(4, r)
}
fn tosses5(r: &Records) {
    tosses(5, r)
}
fn tosses6(r: &Records) {
    tosses(6, r)
}

/// Four tosses; executions with fewer than two `true`s are pruned by `assume`.
/// Hand-derived: 16 executions, 11 complete (C(4,2)+C(4,3)+C(4,4)), 5 pruned.
fn pruned(r: &Records) {
    let v: Vec<u32> = (0..4).map(|_| crate::nondet() as u32).collect();
    crate::assume!(v.iter().sum::<u32>() >= 2);
    r.lock().unwrap().push(v);
}

/// Three tosses; a helper sends to main only on the first toss, so main's receive blocks
/// on the other half. Hand-derived: 8 executions, 4 complete, 4 blocked.
fn blocked(r: &Records) {
    let me = crate::thread::current().id();
    let a = crate::nondet();
    if a {
        crate::thread::spawn(move || crate::send_msg(me, 9u32));
    }
    let b = crate::nondet() as u32;
    let c = crate::nondet() as u32;
    let m: u32 = crate::recv_msg_block();
    r.lock().unwrap().push(vec![a as u32, b, c, m]);
}

/// Three senders and one reader (backward revisits), the reader then tosses twice.
/// Hand-derived: 3 receive results x 4 toss pairs = 12 complete executions.
fn receive(r: &Records) {
    let (tx, rx) = crate::channel::Builder::<u32>::new().build();
    let out = Arc::clone(r);
    let first = tx.clone();
    crate::thread::spawn(move || first.send_msg(1));
    let reader = crate::thread::spawn(move || {
        let v = rx.recv_msg_block();
        let a = crate::nondet() as u32;
        let b = crate::nondet() as u32;
        out.lock().unwrap().push(vec![v, a, b]);
    });
    for value in 2..=3 {
        let tx = tx.clone();
        crate::thread::spawn(move || tx.send_msg(value));
    }
    reader.join().unwrap();
}

/// Two threads toss and send to main, which receives both and tosses once; executions where
/// main's toss disagrees with the first message received are pruned.
fn mixed(r: &Records) {
    let me = crate::thread::current().id();
    for _ in 0..2 {
        crate::thread::spawn(move || {
            let b = crate::nondet() as u32;
            crate::send_msg(me, b);
        });
    }
    let x: u32 = crate::recv_msg_block();
    let y: u32 = crate::recv_msg_block();
    let z = crate::nondet() as u32;
    crate::assume!(z == x);
    r.lock().unwrap().push(vec![x, y, z]);
}

fn sequential(p: Prog) -> (Vec<Vec<u32>>, (usize, usize)) {
    let r: Records = Default::default();
    let s = crate::verify(config(), closure(p, &r));
    Must::set_current(None);
    (sorted(&r), (s.execs, s.block))
}

/// A Must that has run exactly `n` executions of `p` (sequential order).
fn prefix(p: Prog, r: &Records, n: u64) -> Rc<RefCell<Must>> {
    let mut conf = config();
    conf.max_iterations = Some(n);
    let must = Rc::new(RefCell::new(Must::new(conf, false)));
    crate::explore(&must, &Arc::new(closure(p, r)));
    must
}

/// Runs `must` to exhaustion from its current state and saved states.
fn finish(must: &Rc<RefCell<Must>>, p: Prog, r: &Records) {
    must.borrow_mut().config.max_iterations = None;
    if must.borrow_mut().try_revisit() {
        crate::explore(must, &Arc::new(closure(p, r)));
    }
}

fn ser<T: serde::Serialize>(t: &T) -> String {
    serde_json::to_string(t).unwrap()
}

// --- split_current_rqueue ---------------------------------------------------------------

// Five tosses, one execution: the current queue holds one forward revisit per toss, at five
// distinct stamps. The split must return the two lowest keys (5 / 2) with their revisits
// unchanged and a graph equal to the current one, and keep the three highest.
// Vacuity: asserts keys == 5 before splitting. Broken variants caught: returning the high half
// (key order), `nth(keys / 2 - 1)` or `nth(keys / 2 + 1)` (sizes 1/4, 3/2), a graph other than
// the current one, dropping or copying a revisit (union check).
#[test]
fn split_returns_low_keys_with_equal_graph_and_keeps_high() {
    let r: Records = Default::default();
    let must = prefix(tosses5, &r, 1);
    let mut m = must.borrow_mut();
    let before: Vec<(usize, String)> = m.current.rqueue.iter().map(|(k, v)| (*k, ser(v))).collect();
    assert_eq!(before.len(), 5, "fixture: one key per toss");
    let graph_before = ser(&m.current.graph);
    let (graph, low) = m.split_current_rqueue().expect("five keys split");
    assert_eq!(
        ser(&graph),
        graph_before,
        "the taker's graph is the current graph"
    );
    assert_eq!(
        ser(&m.current.graph),
        graph_before,
        "the current graph is unchanged"
    );
    let low_keys: Vec<usize> = low.keys().copied().collect();
    let high_keys: Vec<usize> = m.current.rqueue.keys().copied().collect();
    assert_eq!(low_keys.len(), 2, "the lower half (5 / 2) leaves");
    assert_eq!(high_keys.len(), 3, "the median and above stay");
    assert!(
        low_keys.iter().max() < high_keys.iter().min(),
        "low {low_keys:?} high {high_keys:?}"
    );
    let mut after: Vec<(usize, String)> = low
        .iter()
        .chain(m.current.rqueue.iter())
        .map(|(k, v)| (*k, ser(v)))
        .collect();
    after.sort();
    assert_eq!(
        after, before,
        "every revisit is on exactly one side, unchanged"
    );
    drop(m);
    Must::set_current(None);
}

// Even key counts: two keys split 1/1, four keys split 2/2; the median key (index keys / 2)
// stays. Vacuity: the key counts are asserted before splitting. Broken variant: `split_off`
// at `nth(keys / 2 - 1)` keeps one key too many on the high side (0/2 for two keys returns an
// empty low queue, which the driver would hand out as an empty item).
#[test]
fn split_even_key_counts_halve_and_low_is_never_empty() {
    for (p, k) in [(tosses2 as Prog, 2usize), (tosses4, 4)] {
        let r: Records = Default::default();
        let must = prefix(p, &r, 1);
        let mut m = must.borrow_mut();
        let keys: Vec<usize> = m.current.rqueue.keys().copied().collect();
        assert_eq!(keys.len(), k, "fixture");
        let (_, low) = m.split_current_rqueue().expect("split");
        let low_keys: Vec<usize> = low.keys().copied().collect();
        let high_keys: Vec<usize> = m.current.rqueue.keys().copied().collect();
        assert_eq!(low_keys, keys[..k / 2], "k={k}");
        assert_eq!(high_keys, keys[k / 2..], "k={k}");
        assert!(low.values().all(|v| !v.is_empty()));
        drop(m);
        Must::set_current(None);
    }
}

// Fewer than two keys: None, and the queue is left as it was (zero tosses: empty queue; one
// toss: one key). Vacuity: the key counts 0 and 1 are asserted. Broken variant: a `keys < 1`
// guard would hand out the whole single-key queue (low = everything, current left empty).
#[test]
fn split_with_fewer_than_two_keys_returns_none_and_changes_nothing() {
    for (p, k) in [(tosses0 as Prog, 0usize), (tosses1, 1)] {
        let r: Records = Default::default();
        let must = prefix(p, &r, 1);
        let mut m = must.borrow_mut();
        assert_eq!(m.current.rqueue.len(), k, "fixture");
        let before = ser(&m.current.rqueue);
        assert!(m.split_current_rqueue().is_none(), "k={k}");
        assert_eq!(ser(&m.current.rqueue), before, "k={k}");
        drop(m);
        Must::set_current(None);
    }
}

// The split's claim: each revisit is explored once, here or by the taker, and the set of
// explored graphs is unchanged. For every program and every prefix length n (1 .. total), run
// n executions, split, finish the splitter and (in a fresh Must loaded with the handed-out
// item) the taker; records and (execs, block) summed over both equal the sequential run.
// Covers forward revisits (tosses), backward revisits (receive), pruned and blocked runs.
// Vacuity: counts how many prefixes actually split and asserts it is positive for each
// program. Broken variants caught: keeping the low half too (duplicates), dropping it
// (missing records). Not caught: handing out the high half and keeping the low (mutant M2 in
// the report) passes this test on all five programs, so the median direction is pinned only
// by the white-box key tests above.
#[test]
fn split_at_every_prefix_explores_each_graph_once() {
    let programs: [(&str, Prog, (usize, usize)); 5] = [
        ("tosses4", tosses4, (16, 0)),
        ("pruned", pruned, (11, 5)),
        ("blocked", blocked, (4, 4)),
        ("receive", receive, (12, 0)),
        ("mixed", mixed, (0, 0)),
    ];
    for (name, p, hand) in programs {
        let (want, counts) = sequential(p);
        if name != "mixed" {
            assert_eq!(counts, hand, "{name}: hand-derived sequential counts");
        }
        let total = (counts.0 + counts.1) as u64;
        let mut splits = 0;
        for n in 1..total {
            let r: Records = Default::default();
            let must = prefix(p, &r, n);
            let item = must.borrow_mut().split_current_rqueue();
            finish(&must, p, &r);
            let mut got = must.borrow().stats();
            if let Some(item) = item {
                splits += 1;
                let taker = Rc::new(RefCell::new(Must::new(config(), false)));
                taker.borrow_mut().load_state_stack(vec![item]);
                finish(&taker, p, &r);
                let t = taker.borrow().stats();
                got.execs += t.execs;
                got.block += t.block;
            }
            Must::set_current(None);
            assert_eq!(sorted(&r), want, "{name}: n={n}");
            assert_eq!((got.execs, got.block), counts, "{name}: n={n}");
        }
        assert!(splits > 0, "{name}: no prefix split; the test is vacuous");
    }
}

// Which half leaves, by its effect: the taker gets the lower-stamp revisits, whose subtrees
// are the large ones (the reason for the hand-out). The explored set is the same whichever half
// leaves (each side gets a copy of the graph, and a revisit reads only events up to its stamp),
// so this checks how the executions split between the two sides, not the union of results.
// Six tosses, split after the first execution: the revisit at toss i flips it and explores the
// 2^(5 - i) completions of the later tosses. Hand-derived: the low half (tosses 0, 1, 2) is
// 32 + 16 + 8 = 56 executions for the taker; the splitter keeps its first execution plus the
// high half, 1 + 4 + 2 + 1 = 8. Total 64.
// Fails when the high half is handed out (mutant M2: taker 7, splitter 57).
#[test]
fn split_hands_the_large_low_stamp_subtrees_to_the_taker() {
    let r: Records = Default::default();
    let must = prefix(tosses6, &r, 1);
    let item = must
        .borrow_mut()
        .split_current_rqueue()
        .expect("six keys split");
    finish(&must, tosses6, &r);
    let splitter = must.borrow().stats();
    Must::set_current(None);
    let taker = Rc::new(RefCell::new(Must::new(config(), false)));
    taker.borrow_mut().load_state_stack(vec![item]);
    finish(&taker, tosses6, &r);
    let t = taker.borrow().stats();
    Must::set_current(None);
    assert_eq!((t.execs, t.block), (56, 0), "the taker's executions");
    assert_eq!(
        (splitter.execs, splitter.block),
        (8, 0),
        "the splitter's executions"
    );
    let mut want: Vec<Vec<u32>> = (0..64u32)
        .map(|v| (0..6).map(|i| (v >> (5 - i)) & 1).collect())
        .collect();
    want.sort();
    assert_eq!(sorted(&r), want, "each of the 64 executions once");
}

// --- the hand-out policy (parallel_verify::hand_out_current) -------------------------------

fn partitioned(
    p: Prog,
    threads: usize,
    warmup: usize,
    interval: usize,
    pre: bool,
) -> (Vec<Vec<u32>>, (usize, usize), usize) {
    let mut conf = config();
    conf.partitioned_parallelization = true;
    conf.partitioned_num_threads = Some(threads);
    conf.warmup = warmup;
    conf.iterations_until_split = interval;
    conf.state_batch_size = 1;
    if pre {
        // A choice name the programs never use: the policy looks at emptiness only.
        conf.predetermined_choices = HashMap::from([("unused-1215".to_owned(), vec![vec![true]])]);
    }
    let r: Records = Default::default();
    let run = verify_partitioned_rayon_with(conf, closure(p, &r), PartitionHooks::default());
    Must::set_current(None);
    (
        sorted(&r),
        (run.stats.execs, run.stats.block),
        run.tasks_spawned,
    )
}

// Six tosses make only forward revisits, so before 15acf59 nothing was ever saved and no task
// was spawned at any pool size. With 4 workers the current queue must now be handed out
// (tasks_spawned > 0) and the run must still equal the sequential one.
// Fails on 1fe60fc: tasks_spawned == 0 (and the split method does not exist).
#[test]
fn forward_only_program_hands_out_current_queue_to_idle_workers() {
    let (want, counts) = sequential(tosses6);
    assert_eq!(counts, (64, 0));
    for threads in [2, 4, 8] {
        for interval in [1, 2, 5] {
            let (got, c, spawned) = partitioned(tosses6, threads, 1, interval, false);
            assert!(
                spawned > 0,
                "threads={threads} interval={interval}: no hand-out"
            );
            assert_eq!(got, want, "threads={threads} interval={interval}");
            assert_eq!(c, counts, "threads={threads} interval={interval}");
        }
    }
}

// One worker: the root is the only open task (open + items + 1 >= workers), so no current
// queue is handed out and a forward-only program spawns no task. Vacuity: the same program
// spawns tasks at 2 workers (previous test). Broken variant: a policy without the worker
// bound (or with `>` for `>=`) spawns here.
#[test]
fn one_worker_never_hands_out() {
    let (want, counts) = sequential(tosses6);
    for interval in [1, 3] {
        let (got, c, spawned) = partitioned(tosses6, 1, 1, interval, false);
        assert_eq!(spawned, 0, "interval={interval}");
        assert_eq!((got, c), (want.clone(), counts));
    }
}

// Predetermined choices set (non-empty map): no current-queue hand-out, so a forward-only
// program spawns no task at 4 workers, and the results equal the sequential run.
// Vacuity: without the map the same configuration spawns tasks (asserted here). Broken
// variant: dropping the `predetermined_choices.is_empty()` guard spawns tasks.
#[test]
fn predetermined_choices_disable_the_current_hand_out() {
    let (want, counts) = sequential(tosses6);
    let (_, _, without) = partitioned(tosses6, 4, 1, 1, false);
    assert!(
        without > 0,
        "vacuity: the configuration hands out without the map"
    );
    for threads in [2, 4, 8] {
        let (got, c, spawned) = partitioned(tosses6, threads, 1, 1, true);
        assert_eq!(spawned, 0, "threads={threads}");
        assert_eq!(got, want, "threads={threads}");
        assert_eq!(c, counts, "threads={threads}");
    }
}

// The named-choice hazard the guard exists for: a choice's thread index is assigned at first
// use and frozen in the assigning task's map; a taker starts from the map frozen after the
// warmup. Main tosses a, b (forward revisits; both `true` in the first execution, the
// warmup). Thread t0 always calls `named_nondet("c")` (index 0 in the warmup); t1 calls it
// only when !a, t2 only when !b, so neither is assigned in the warmup. In sequential order
// t2 is met first ((a, b) = (T, F)) and gets index 1, t1 gets 2; a taker handed the a = F
// half meets t1 first and might give it index 1. Predetermined values: index 0 -> true,
// 1 -> false, 2 -> true, so a different index changes t1's value. With the guard, records
// equal the sequential run at every pool size.
// Vacuity: this program still passes with the guard removed (mutant M1, see the report): the
// index divergence the guard prevents was not observed here, so the guard itself is pinned
// only by `predetermined_choices_disable_the_current_hand_out`. Kept as the results-equal-
// sequential check with predetermined choices set.
#[test]
fn predetermined_named_choices_match_sequential_at_every_pool_size() {
    fn prog(r: &Records) {
        let a = crate::nondet();
        let b = crate::nondet();
        let pad = crate::nondet() as u32;
        let out = Arc::clone(r);
        let t0 = crate::thread::spawn(|| crate::named_nondet("c") as u32);
        let t1 = crate::thread::spawn(move || {
            if !a {
                crate::named_nondet("c") as u32
            } else {
                7
            }
        });
        let t2 = crate::thread::spawn(move || {
            if !b {
                crate::named_nondet("c") as u32
            } else {
                7
            }
        });
        let v = vec![
            a as u32,
            b as u32,
            pad,
            t0.join().unwrap(),
            t1.join().unwrap(),
            t2.join().unwrap(),
        ];
        out.lock().unwrap().push(v);
    }
    let choices = HashMap::from([("c".to_owned(), vec![vec![true], vec![false], vec![true]])]);
    let mut conf = config();
    conf.predetermined_choices = choices.clone();
    let r: Records = Default::default();
    let s = crate::verify(conf, closure(prog, &r));
    Must::set_current(None);
    let want = sorted(&r);
    for threads in [1, 2, 4, 8] {
        let mut conf = config();
        conf.partitioned_parallelization = true;
        conf.partitioned_num_threads = Some(threads);
        conf.warmup = 1;
        conf.iterations_until_split = 1;
        conf.state_batch_size = 1;
        conf.predetermined_choices = choices.clone();
        let r2: Records = Default::default();
        let run =
            verify_partitioned_rayon_with(conf, closure(prog, &r2), PartitionHooks::default());
        Must::set_current(None);
        assert_eq!(sorted(&r2), want, "threads={threads}");
        assert_eq!(
            (run.stats.execs, run.stats.block),
            (s.execs, s.block),
            "threads={threads}"
        );
    }
}

// Pool sizes 1, 2, 4, 8 and several chunk sizes on programs with forward revisits only,
// backward revisits, pruned and blocked executions: records and (execs, block) equal the
// sequential run. Equivalence coverage: it passes before 15acf59 and before 6742965 too (a
// plain `assume` does not set the stop flag; the conformance-prune tests below pin 6742965).
// It is the regression net for the hand-out, which changes the order only, not the set.
#[test]
fn pool_sizes_and_chunks_equal_sequential() {
    let programs: [(&str, Prog); 5] = [
        ("tosses6", tosses6),
        ("pruned", pruned),
        ("blocked", blocked),
        ("receive", receive),
        ("mixed", mixed),
    ];
    for (name, p) in programs {
        let (want, counts) = sequential(p);
        for threads in [1, 2, 4, 8] {
            for (warmup, interval) in [(1, 1), (1, 2), (2, 3), (3, 1)] {
                let (got, c, _) = partitioned(p, threads, warmup, interval, false);
                assert_eq!(
                    got, want,
                    "{name} threads={threads} w={warmup} i={interval}"
                );
                assert_eq!(
                    c, counts,
                    "{name} threads={threads} w={warmup} i={interval}"
                );
            }
        }
    }
}

// --- 6742965: an execution that ends at the iteration limit is closed ---------------------
//
// The stop flag is set by a conformance prune (`conf_prune`), a threshold or a probe; a plain
// `assume` blocks the execution without setting it (both tests below with `assume`-pruned
// programs pass on 12d29ed, which is why they are not the fixture for 6742965). The fixture
// is a conformance context that prunes on a visible thread's failed `traceforge::assert`:
// `ConfMode::Precheck` (reports and prunes, no gate), set on the Must directly.

fn pruning_conf(m: &mut Must) {
    let ctx = crate::conformance::ctx::ConfCtx::gate_disabled(
        m.config.clone(),
        vec!["v".to_owned()],
        crate::conformance::ctx::ConfMode::Precheck,
    );
    m.config.keep_going_after_error = true;
    m.conf = Some(Box::new(ctx));
}

/// A visible thread `v` tosses `k` bits and asserts that at least two are set; it records the
/// bits after the assertion (the pruning thread keeps running its own code). With the
/// pruning context, every failing execution is pruned (ends `ConfPrune`, counted blocked).
fn visible_assert(k: usize, r: &Records) {
    let out = Arc::clone(r);
    crate::thread::Builder::new()
        .name("v".to_owned())
        .spawn(move || {
            let v: Vec<u32> = (0..k).map(|_| crate::nondet() as u32).collect();
            crate::assert(v.iter().sum::<u32>() >= 2);
            out.lock().unwrap().push(v);
        })
        .unwrap()
        .join()
        .unwrap();
}
fn visible_assert2(r: &Records) {
    visible_assert(2, r)
}
fn visible_assert4(r: &Records) {
    visible_assert(4, r)
}

/// A Must with the pruning context that has run `n` executions of `p` (None: all).
fn conf_must(p: Prog, r: &Records, n: Option<u64>) -> Rc<RefCell<Must>> {
    let mut conf = config();
    conf.max_iterations = n;
    let must = Rc::new(RefCell::new(Must::new(conf, false)));
    pruning_conf(&mut must.borrow_mut());
    crate::explore(&must, &Arc::new(closure(p, r)));
    must
}

// White-box, sequential Must, chunks of one execution. `visible_assert2`: 4 executions, 1
// complete ((1, 1)) and 3 pruned; `visible_assert4`: 16, 11 complete, 5 pruned. Running one
// execution at a time (limit n, then `try_revisit` + `explore` with limit n + 1, as the
// driver does) must give the records and counts of one uninterrupted run, and after every
// chunk the Must must not be stopped.
// Fails on 12d29ed: `is_stopped()` is true at a boundary after a pruned execution (and the
// next chunk's execution is cut before its first step). Vacuity: asserts that at least one
// chunk ended with a pruned execution.
#[test]
fn chunk_boundary_after_a_conformance_prune_clears_the_stop_flag() {
    for (name, p) in [
        ("visible_assert2", visible_assert2 as Prog),
        ("visible_assert4", visible_assert4),
    ] {
        let r0: Records = Default::default();
        let whole = conf_must(p, &r0, None);
        let want = sorted(&r0);
        let counts = (whole.borrow().stats().execs, whole.borrow().stats().block);
        Must::set_current(None);
        if name == "visible_assert2" {
            assert_eq!(counts, (1, 3), "hand-derived");
        } else {
            // 16 executions, complete iff at least two bits set: 11.
            assert_eq!(counts, (11, 5), "hand-derived");
        }
        let r: Records = Default::default();
        let must = conf_must(p, &r, Some(1));
        let mut after_prune = 0;
        let mut prev_block = 0;
        let mut n = 1;
        loop {
            let (s, stopped) = {
                let m = must.borrow();
                (m.stats(), m.is_stopped())
            };
            if s.block > prev_block {
                after_prune += 1;
            }
            prev_block = s.block;
            assert!(
                !stopped,
                "{name}: stopped at the boundary after {n} executions"
            );
            if !must.borrow_mut().try_revisit() {
                break;
            }
            n += 1;
            must.borrow_mut().config.max_iterations = Some(n);
            crate::explore(&must, &Arc::new(closure(p, &r)));
        }
        let s = must.borrow().stats();
        Must::set_current(None);
        assert!(
            after_prune > 0,
            "{name}: vacuous, no boundary after a prune"
        );
        assert_eq!((s.execs, s.block), counts, "{name}");
        assert_eq!(sorted(&r), want, "{name}");
    }
}

// The same through the partitioned driver (the path 6742965 names), with the pruning context
// installed by the `on_must` hook on every worker's Must: one worker (no hand-out possible,
// isolating 6742965) and 2 and 4 workers, warmups 1..3 and intervals 1..4. Records and
// (execs, block) equal the uninterrupted sequential run.
// Fails on 12d29ed (the next chunk's first execution is cut after a pruned one).
#[test]
fn partitioned_chunks_after_conformance_prunes_equal_sequential() {
    let r0: Records = Default::default();
    let whole = conf_must(visible_assert4, &r0, None);
    let want = sorted(&r0);
    let counts = (whole.borrow().stats().execs, whole.borrow().stats().block);
    Must::set_current(None);
    assert_eq!(counts, (11, 5), "hand-derived");
    for threads in [1, 2, 4] {
        for warmup in 1..=3 {
            for interval in 1..=4 {
                let mut conf = config();
                conf.partitioned_parallelization = true;
                conf.partitioned_num_threads = Some(threads);
                conf.warmup = warmup;
                conf.iterations_until_split = interval;
                conf.state_batch_size = 1;
                let hooks = PartitionHooks {
                    on_must: Arc::new(pruning_conf),
                    ..PartitionHooks::default()
                };
                let r: Records = Default::default();
                let run = verify_partitioned_rayon_with(conf, closure(visible_assert4, &r), hooks);
                Must::set_current(None);
                let at = format!("threads={threads} w={warmup} i={interval}");
                assert_eq!((run.stats.execs, run.stats.block), counts, "{at}");
                assert_eq!(sorted(&r), want, "{at}");
            }
        }
    }
}

// The chunked driver with one worker and chunk sizes 1..4 on programs whose executions end
// `assume`-pruned or blocked at chunk boundaries: counts and records equal the sequential
// run, hand-derived counts asserted. Vacuity: passes on 12d29ed too (neither ending sets the
// stop flag); kept as the "blocked or pruned at chunk boundaries" half of the brief for plain
// (non-conformance) runs.
#[test]
fn one_worker_chunks_count_like_sequential_with_pruned_and_blocked_ends() {
    for (name, p, hand) in [
        ("pruned", pruned as Prog, (11, 5)),
        ("blocked", blocked, (4, 4)),
        ("mixed", mixed, (0, 0)),
    ] {
        let (want, counts) = sequential(p);
        if name != "mixed" {
            assert_eq!(counts, hand, "{name}");
        }
        for warmup in 1..=3 {
            for interval in 1..=4 {
                let (got, c, spawned) = partitioned(p, 1, warmup, interval, false);
                assert_eq!(
                    c, counts,
                    "{name} w={warmup} i={interval} spawned={spawned}"
                );
                assert_eq!(got, want, "{name} w={warmup} i={interval}");
            }
        }
    }
}
