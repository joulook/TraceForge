#![cfg(feature = "symbolic")]
//! Developer tests (2026-12-19) for the maximal outcome of a constraint
//! evaluation deleted by a backward revisit (`Must::is_maximal_constraint`).
//! Every test records each execution's outcome tuple and checks:
//! the number of executions (complete + blocked) equals the number of recorded
//! tuples, there are no duplicates, the set equals the hand-derived set of
//! consistent graphs, and every tuple is satisfiable (brute force over a small
//! integer range, enough for these linear one-variable literals).
//!
//! Notation: `r` is the value read by t2's tag-1 receive: 0 from main (read
//! first under LTR), 1 from t3 (only through t3's backward revisit of `r`).

use std::sync::{Arc, Mutex};
use traceforge::{
    recv_tagged_msg_block, send_tagged_msg, symbolic, thread, verify, Config, SchedulePolicy,
};

fn cfg() -> Config {
    Config::builder()
        .with_policy(SchedulePolicy::LTR)
        .with_symbolic(true)
        .build()
}

fn cfg_keep_going() -> Config {
    Config::builder()
        .with_policy(SchedulePolicy::LTR)
        .with_symbolic(true)
        .with_keep_going_after_error(true)
        .build()
}

/// Some integer in [-5, 5] satisfies `f`.
fn sat_in_range(f: impl Fn(i64) -> bool) -> bool {
    (-5i64..=5).any(f)
}

/// Common checks; returns the sorted outcomes.
fn check<T: Ord + Clone + std::fmt::Debug>(
    name: &str,
    seen: &Arc<Mutex<Vec<T>>>,
    runs: usize,
    mut want: Vec<T>,
    sat: impl Fn(&T) -> bool,
) {
    let mut got = seen.lock().unwrap().clone();
    got.sort();
    println!("{name} runs={runs} outcomes={got:?}");
    assert_eq!(runs, got.len(), "{name}: executions != recorded outcomes");
    let mut dedup = got.clone();
    dedup.dedup();
    assert_eq!(dedup.len(), got.len(), "{name}: duplicate outcomes");
    for t in &got {
        assert!(sat(t), "{name}: unsatisfiable outcome {t:?}");
    }
    want.sort();
    assert_eq!(got, want, "{name}: outcome set");
}

/// D1. The forcing literal lives in another thread, t4, which is deleted by
/// the revisit together with the forced constraint.
/// t2: r; send go to t4; wait for t4's done; x; c = eval(x > 0).
/// t4: wait for go; x; d = eval(x <= 0); send done to t2.
/// Both d and c are porf-after r and not porf-before t3's send: deleted.
/// t3: wait for t5's tag-9 message; send r's second source (w).
/// t5: send tag 9 to t3.
/// Why t5: under LTR a blocked receive is woken only when no thread is
/// runnable, so without t5, t3's send runs while t2 waits for t4's done,
/// before c exists (first draft of this test; it then passed before the fix).
/// With t5, t2 and t3 are both blocked, woken together, and t2 (lower id)
/// evaluates c before t3 sends. Neither t5 nor t3 is porf-after r.
/// Stamp order r < d < c < w. Consistent graphs: r in {0, 1} x (d, c) in
/// {(T, F), (F, T)} = 4. Maximal rule (ConDpor prevF): d's F = {} so d = T;
/// c's F = {d = T} so c = F is maximal: the revisit from (d, c) = (T, F) is
/// accepted, the one from (F, T) is refused (d not maximal). The old rule
/// (kept graph only, no constraints there) calls c = F non-maximal and loses
/// both r = 1 executions.
#[test]
fn d1_forcing_literal_in_another_deleted_thread() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let t4id: thread::ThreadId = recv_tagged_msg_block(|_, t| t == Some(7));
            send_tagged_msg(t4id, 5, ());
            let _: () = recv_tagged_msg_block(|_, t| t == Some(6));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let c = symbolic::eval(x.gt(symbolic::int_val(0)));
            (r, c)
        });
        let t2id = t2.thread().id();
        let t4 = thread::spawn(move || {
            let _: () = recv_tagged_msg_block(|_, t| t == Some(5));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let d = symbolic::eval(x.le(symbolic::int_val(0)));
            send_tagged_msg(t2id, 6, ());
            d
        });
        send_tagged_msg(t2id, 7, t4.thread().id());
        send_tagged_msg(t2id, 1, 0u32);
        let t3 = thread::spawn(move || {
            let _: () = recv_tagged_msg_block(|_, t| t == Some(9));
            send_tagged_msg(t2id, 1, 1u32);
        });
        let t3id = t3.thread().id();
        let t5 = thread::spawn(move || {
            send_tagged_msg(t3id, 9, ());
        });
        let x = symbolic::fresh_int();
        send_tagged_msg(t2id, 2, x.clone());
        send_tagged_msg(t4.thread().id(), 2, x);
        let (r, c) = t2.join().unwrap();
        let d = t4.join().unwrap();
        t3.join().unwrap();
        t5.join().unwrap();
        s2.lock().unwrap().push((r, d, c));
    });
    let want = vec![(0, true, false), (0, false, true), (1, true, false), (1, false, true)];
    check("D1", &seen, stats.execs + stats.block, want, |&(_, d, c)| {
        sat_in_range(|x| (x <= 0) == d && (x > 0) == c)
    });
    assert_eq!((stats.execs, stats.block), (4, 0));
}

/// D2. Two deleted literals force a third jointly, and the lost executions
/// carry an assertion failure.
/// t2: r; x; d = eval(x >= 0); c1 = eval(x <= 0); c2 = eval(x != 0).
/// Consistent (d, c1, c2): (T, T, F) [x = 0], (T, F, T) [x > 0],
/// (F, T, T) [x < 0]; times r in {0, 1} = 6 tuples.
/// Revisit from (T, T, F): d's F = {} -> T ok; c1's F = {d} -> x <= 0 sat ->
/// T ok; c2's F = {d, c1} = {x = 0} -> x != 0 unsat -> F ok: accepted.
/// From (T, F, T): c1 = F not maximal. From (F, T, T): d = F not maximal.
/// So r = 1 is reached once and explores its 3 tuples. The old rule (no
/// literals kept) calls c2 = F non-maximal: no r = 1 execution at all.
/// main asserts `r == 1 -> x != 0` (i.e. not (r == 1 and c2 == F)): exactly
/// one execution, (1, T, T, F), fails. Expected: execs = 5, block = 1 (the
/// failure, under keep_going_after_error). Before the fix: execs = 3,
/// block = 0, the failure is missed.
#[test]
fn d2_joint_forcing_by_two_deleted_literals_hides_a_failure() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg_keep_going(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let d = symbolic::eval(x.clone().ge(symbolic::int_val(0)));
            let c1 = symbolic::eval(x.clone().le(symbolic::int_val(0)));
            let c2 = symbolic::eval(x.equals(symbolic::int_val(0)).not());
            (r, d, c1, c2)
        });
        let t2id = t2.thread().id();
        send_tagged_msg(t2id, 1, 0u32);
        let t3 = thread::spawn(move || {
            send_tagged_msg(t2id, 1, 1u32);
        });
        let x = symbolic::fresh_int();
        send_tagged_msg(t2id, 2, x);
        let out = t2.join().unwrap();
        t3.join().unwrap();
        s2.lock().unwrap().push(out);
        traceforge::assert(!(out.0 == 1 && !out.3));
    });
    let want = vec![
        (0, true, true, false),
        (0, true, false, true),
        (0, false, true, true),
        (1, true, true, false),
        (1, true, false, true),
        (1, false, true, true),
    ];
    check("D2", &seen, stats.execs + stats.block, want, |&(_, d, c1, c2)| {
        sat_in_range(|x| (x >= 0) == d && (x <= 0) == c1 && (x != 0) == c2)
    });
    assert_eq!((stats.execs, stats.block), (5, 1), "D2: failures (block) count");
}

/// D3. The revisiting send is porf-after a constraint k (kept), and a deleted
/// literal d together with k forces the deleted c.
/// t2: r; x; d = eval(x >= 0); c = eval(x != 0).
/// t3: x; k = eval(x <= 0); send r's second source (w).
/// Stamp order d < c < k; k is porf-before w, so kept; d, c deleted.
/// Consistent (d, c, k): (T, T, F) [x > 0], (T, F, T) [x = 0],
/// (F, T, T) [x < 0]; times r in {0, 1} = 6.
/// Revisit from (T, F, T): c's F = {d, k} = {x = 0} -> F ok (needs both d,
/// from the first clause, and k, from the porf clause); d's F = {k} ->
/// x >= 0 sat -> T ok: accepted. From (T, T, F): c's F = {d, k = F} -> T ok:
/// accepted. From (F, T, T): d = F not maximal (F = {k}).
/// After the revisit, kept k = F gives (d, c) forced (T, T); kept k = T gives
/// (T, F) then the forward revisit of d gives (F, T).
/// The old rule (kept graph: {k}) finds x != 0 sat with x <= 0 and refuses
/// the (T, F, T) revisit: loses (1, T, F, T) and (1, F, T, T).
/// Dropping the porf clause (F = {d}) loses the same two.
#[test]
fn d3_deleted_and_porf_kept_literals_force_jointly() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let d = symbolic::eval(x.clone().ge(symbolic::int_val(0)));
            let c = symbolic::eval(x.equals(symbolic::int_val(0)).not());
            (r, d, c)
        });
        let t2id = t2.thread().id();
        send_tagged_msg(t2id, 1, 0u32);
        let t3 = thread::spawn(move || {
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let k = symbolic::eval(x.le(symbolic::int_val(0)));
            send_tagged_msg(t2id, 1, 1u32);
            k
        });
        let x = symbolic::fresh_int();
        send_tagged_msg(t2id, 2, x.clone());
        send_tagged_msg(t3.thread().id(), 2, x);
        let (r, d, c) = t2.join().unwrap();
        let k = t3.join().unwrap();
        s2.lock().unwrap().push((r, d, c, k));
    });
    let want = vec![
        (0, true, true, false),
        (0, true, false, true),
        (0, false, true, true),
        (1, true, true, false),
        (1, true, false, true),
        (1, false, true, true),
    ];
    check("D3", &seen, stats.execs + stats.block, want, |&(_, d, c, k)| {
        sat_in_range(|x| (x >= 0) == d && (x != 0) == c && (x <= 0) == k)
    });
    assert_eq!((stats.execs, stats.block), (6, 0));
}

/// D4 (task 5: no satisfiability check after a backward revisit). The
/// revisit keeps a constraint `a` added before the receive (main, stamp
/// before r) and a constraint `k` porf-before the revisiting send (t3), and
/// re-adds a constraint `c` that both constrain.
/// main: x; a = eval(x >= 0); then r's first source.
/// t2: r; x; c = eval(x <= 0).   t3: x; k = eval(x >= 1); send w.
/// Consistent (a, c, k): (T, T, F) [x = 0], (T, F, T) [x >= 1],
/// (F, T, F) [x < 0]; times r in {0, 1} = 6. (T, T, T) is inconsistent.
/// Revisits: from (T, F, T) c's F = {a, k} -> x <= 0 unsat -> F ok;
/// the other two: c = T, sat -> ok. All three accepted; after each, c is
/// forced by the kept a and k, giving one r = 1 execution each.
/// A counterexample to "the kept literals are satisfiable and every later
/// constraint is checked" would show up here as an r = 1 tuple outside the
/// set, e.g. (1, T, T, T) if c were chosen against a solver that lacks the
/// kept k (k replayed after c), or a panic "both a constraint and its
/// negation are unsatisfiable".
#[test]
fn d4_kept_literals_after_a_revisit_stay_consistent() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let c = symbolic::eval(x.le(symbolic::int_val(0)));
            (r, c)
        });
        let t2id = t2.thread().id();
        let x = symbolic::fresh_int();
        let a = symbolic::eval(x.clone().ge(symbolic::int_val(0)));
        send_tagged_msg(t2id, 1, 0u32);
        let t3 = thread::spawn(move || {
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let k = symbolic::eval(x.ge(symbolic::int_val(1)));
            send_tagged_msg(t2id, 1, 1u32);
            k
        });
        send_tagged_msg(t2id, 2, x.clone());
        send_tagged_msg(t3.thread().id(), 2, x);
        let (r, c) = t2.join().unwrap();
        let k = t3.join().unwrap();
        s2.lock().unwrap().push((r, a, c, k));
    });
    let want = vec![
        (0, true, true, false),
        (0, true, false, true),
        (0, false, true, false),
        (1, true, true, false),
        (1, true, false, true),
        (1, false, true, false),
    ];
    check("D4", &seen, stats.execs + stats.block, want, |&(_, a, c, k)| {
        sat_in_range(|x| (x >= 0) == a && (x <= 0) == c && (x >= 1) == k)
    });
    assert_eq!((stats.execs, stats.block), (6, 0));
}
