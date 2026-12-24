#![cfg(feature = "symbolic")]
//! Side-task probe (2026-12-19): does the maximal-outcome test of a deleted
//! `ConstraintEval` (`Must::is_maximal_constraint`), which reads the literals
//! of the revisit's restricted graph only, lose or duplicate executions in a
//! message-only run? Each test records every execution's outcome and compares
//! the set with the hand-derived set of consistent graphs.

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

/// P1. Thread t2 first receives a tag-1 message `r` (from main, value 0, or
/// from t3, value 1), then the symbolic `x`, then evaluates `x <= 0` (d) and
/// `x > 0` (c). Consistent graphs: r in {0, 1} x (d, c) in {(T, F), (F, T)}
/// = 4. Under LTR, r first reads main's 0; t3's send then revisits r and
/// deletes d and c. With d = T (its preferred outcome), c = F is forced by
/// d's literal, but d's literal is deleted with it, so a test that reads the
/// kept literals only finds `x > 0` satisfiable and calls c = F non-maximal.
#[test]
fn p1_deleted_literal_forces_the_outcome() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let d = symbolic::eval(x.clone().le(symbolic::int_val(0)));
            let c = symbolic::eval(x.gt(symbolic::int_val(0)));
            (r, d, c)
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
    });
    let mut got = seen.lock().unwrap().clone();
    got.sort();
    println!("P1 execs={} block={} outcomes={:?}", stats.execs, stats.block, got);
    let mut want = vec![(0, true, false), (0, false, true), (1, true, false), (1, false, true)];
    want.sort();
    assert_eq!(got, want);
}

/// P2. As P1, but the second literal lives in t3, which is kept by the
/// revisit: t2 evaluates `x > 0` (c) after r; t3 receives `x`, evaluates
/// `x < 0` (k) and then sends r's second source. Consistent graphs:
/// r in {0, 1} x (c, k) in {(T, F), (F, T), (F, F)} = 6.
#[test]
fn p2_kept_literal_after_the_deleted_one() {
    let seen: Arc<Mutex<Vec<(u32, bool, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let c = symbolic::eval(x.gt(symbolic::int_val(0)));
            (r, c)
        });
        let t2id = t2.thread().id();
        send_tagged_msg(t2id, 1, 0u32);
        let t3 = thread::spawn(move || {
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let k = symbolic::eval(x.lt(symbolic::int_val(0)));
            send_tagged_msg(t2id, 1, 1u32);
            k
        });
        let x = symbolic::fresh_int();
        send_tagged_msg(t2id, 2, x.clone());
        send_tagged_msg(t3.thread().id(), 2, x);
        let (r, c) = t2.join().unwrap();
        let k = t3.join().unwrap();
        s2.lock().unwrap().push((r, c, k));
    });
    let mut got = seen.lock().unwrap().clone();
    got.sort();
    println!("P2 execs={} block={} outcomes={:?}", stats.execs, stats.block, got);
    let mut want = vec![
        (0, true, false),
        (0, false, true),
        (0, false, false),
        (1, true, false),
        (1, false, true),
        (1, false, false),
    ];
    want.sort();
    assert_eq!(got, want);
}

/// Control for P1: the same program without `d`. Consistent graphs:
/// r in {0, 1} x c in {T, F} = 4. If this passes, P1's loss comes from `d`.
#[test]
fn p1_control_without_the_forcing_literal() {
    let seen: Arc<Mutex<Vec<(u32, bool)>>> = Arc::new(Mutex::new(Vec::new()));
    let s2 = seen.clone();
    let stats = verify(cfg(), move || {
        let t2 = thread::spawn(|| {
            let r: u32 = recv_tagged_msg_block(|_, t| t == Some(1));
            let x: symbolic::SymExpr = recv_tagged_msg_block(|_, t| t == Some(2));
            let c = symbolic::eval(x.gt(symbolic::int_val(0)));
            (r, c)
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
    });
    let mut got = seen.lock().unwrap().clone();
    got.sort();
    println!("P1c execs={} block={} outcomes={:?}", stats.execs, stats.block, got);
    assert_eq!(got, vec![(0, false), (0, true), (1, false), (1, true)]);
}
