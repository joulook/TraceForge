//! Developer tests for 12d29ed (runtime: cancel a stopped task's continuation cooperatively).
//!
//! Derived claims: when an execution stops (an `assume` prunes it, or it ends blocked) while
//! other tasks are parked, every parked task's stack is unwound, so its destructors run, and
//! no task of that execution is left running into the next one; the continuation is reused
//! by later executions; a genuine user panic still reaches the caller with its own payload; a
//! user function that catches the unwind and runs on (even yields again) neither hangs nor
//! corrupts later executions.
//!
//! Guards count constructions and destructions in per-test counters (tests of one binary run
//! in parallel). Every program also asserts, at the start of main, that no guard of an
//! earlier execution is alive: a task left running across executions fails that check inside
//! the run. Runs that could hang are started on a helper thread with a deadline.
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use traceforge::thread;
use traceforge::{Config, Stats};

#[derive(Clone, Default)]
struct Counts {
    made: Arc<AtomicUsize>,
    dropped: Arc<AtomicUsize>,
    /// Destructors that ran during an unwind.
    unwound: Arc<AtomicUsize>,
}

impl Counts {
    fn guard(&self) -> Guard {
        self.made.fetch_add(1, Ordering::SeqCst);
        Guard {
            c: self.clone(),
            on_unwind: None,
        }
    }
    fn guard_with(&self, on_unwind: fn()) -> Guard {
        self.made.fetch_add(1, Ordering::SeqCst);
        Guard {
            c: self.clone(),
            on_unwind: Some(on_unwind),
        }
    }
    fn live(&self) -> usize {
        self.made.load(Ordering::SeqCst) - self.dropped.load(Ordering::SeqCst)
    }
    fn assert_none_live(&self) {
        assert_eq!(self.live(), 0, "a guard of an earlier execution is alive");
    }
}

struct Guard {
    c: Counts,
    on_unwind: Option<fn()>,
}

impl Drop for Guard {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.c.unwound.fetch_add(1, Ordering::SeqCst);
            if let Some(f) = self.on_unwind {
                f();
            }
        }
        self.c.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

fn config() -> Config {
    Config::builder()
        .with_seed(0)
        .with_cons_type(traceforge::ConsType::FIFO)
        .build()
}

/// Runs `f` on a helper thread; fails the test if it does not return within `secs`.
fn within<T: Send + 'static>(secs: u64, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let r = catch_unwind(AssertUnwindSafe(f));
        let _ = tx.send(r);
    });
    match rx.recv_timeout(Duration::from_secs(secs)) {
        Ok(Ok(v)) => v,
        Ok(Err(p)) => {
            println!("the run panicked: {}", message(&p));
            std::panic::resume_unwind(p)
        }
        Err(_) => panic!("the run did not return within {secs} s (hang)"),
    }
}

fn message(p: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string payload>".to_owned()
    }
}

/// Main spawns a receiver that never gets a message (parked in a blocked receive), a tosser
/// that may prune, and a thread whose closure owns a guard and may not have started when the
/// execution stops; main itself tosses and may prune. Every task holds a guard.
/// Hand-derived: tosses a (tosser), b (main); assume(a) and assume(b) prune 3 of 4
/// combinations; the surviving one ends blocked (the receiver waits forever). So 0 complete
/// executions, and 4 that are blocked or pruned.
fn parked_program(c: &Counts) -> Stats {
    let c = c.clone();
    traceforge::verify(config(), move || {
        c.assert_none_live();
        let _m = c.guard();
        let c1 = c.clone();
        thread::spawn(move || {
            let _g = c1.guard();
            let _: u32 = traceforge::recv_msg_block();
        });
        let c2 = c.clone();
        thread::spawn(move || {
            let _g = c2.guard();
            let a = traceforge::nondet();
            traceforge::assume!(a);
        });
        let owned = c.guard();
        thread::spawn(move || {
            let _keep = &owned;
        });
        let b = traceforge::nondet();
        traceforge::assume!(b);
    })
}

// Parked tasks' destructors run at the stop, and none survives into the next execution.
// Fails on a broken `cancel` that reports success without resuming the task with `Cancel`
// (guards leak: made > dropped, and the in-run check fires in the second execution).
// Passes on 1fe60fc too (generator's cancel also unwinds): this guards the new path.
// Vacuity: asserts that guards were made, that some were dropped during an unwind (so the
// stop really found parked tasks), and the hand-derived counts.
#[test]
fn stopped_execution_runs_parked_destructors() {
    let c = Counts::default();
    let s = within(120, {
        let c = c.clone();
        move || parked_program(&c)
    });
    assert_eq!((s.execs, s.block), (0, 4), "hand-derived");
    assert!(c.made.load(Ordering::SeqCst) >= 4 * 3);
    assert!(
        c.unwound.load(Ordering::SeqCst) > 0,
        "no destructor ran during an unwind"
    );
    assert_eq!(c.live(), 0, "parked tasks' guards leaked");
}

// Many stopped executions in a row reuse the continuations: 2^6 executions, each ending
// blocked with a receiver parked; every execution's records are present exactly once, and
// no guard leaks. Hand-derived: 64 blocked executions, 0 complete, 64 distinct records.
// Fails if a continuation is left unusable after the cooperative cancel (the next execution
// would panic "must have a function to run" or run a stale function).
#[test]
fn continuations_are_reused_after_many_cancels() {
    let c = Counts::default();
    let rec: Arc<Mutex<Vec<u32>>> = Default::default();
    let (c2, rec2) = (c.clone(), rec.clone());
    let s = within(300, move || {
        traceforge::verify(config(), move || {
            c2.assert_none_live();
            let c3 = c2.clone();
            thread::spawn(move || {
                let _g = c3.guard();
                let _: u32 = traceforge::recv_msg_block();
            });
            let c4 = c2.clone();
            thread::spawn(move || {
                let _g = c4.guard();
                let _: u64 = traceforge::recv_msg_block();
            });
            let mut v = 0u32;
            for i in 0..6 {
                v |= (traceforge::nondet() as u32) << i;
            }
            rec2.lock().unwrap().push(v);
        })
    });
    assert_eq!((s.execs, s.block), (0, 64), "hand-derived");
    let mut r = rec.lock().unwrap().clone();
    r.sort();
    assert_eq!(r, (0..64).collect::<Vec<u32>>());
    assert_eq!(c.made.load(Ordering::SeqCst), 128);
    assert_eq!(c.live(), 0);
    assert_eq!(c.unwound.load(Ordering::SeqCst), 128);
}

// A genuine user panic in a spawned thread, while another thread is parked and after earlier
// executions were cancelled, reaches the caller with its own message; then a fresh `verify`
// on the same OS thread (same continuation pool) works and counts as hand-derived.
// Fails on a variant whose body swallows every payload (not only `CancelUnwind`): verify
// would return normally. Vacuity: the panic fires only in the last execution in toss order
// (both tosses true), so earlier executions were stopped and cancelled before it.
#[test]
fn user_panic_reaches_caller_with_its_message_and_runtime_recovers() {
    let c = Counts::default();
    let c2 = c.clone();
    let (first, second) = within(120, move || {
        let c3 = c2.clone();
        let first = catch_unwind(AssertUnwindSafe(move || {
            traceforge::verify(config(), move || {
                let c4 = c3.clone();
                thread::spawn(move || {
                    let _g = c4.guard();
                    let _: u32 = traceforge::recv_msg_block();
                });
                let a = traceforge::nondet();
                let b = traceforge::nondet();
                let h = thread::spawn(move || {
                    if a && b {
                        panic!("user boom 1215 a={a} b={b}");
                    }
                });
                let _ = h.join();
            })
        }));
        let second = parked_program(&Counts::default());
        (
            first.map(|s| (s.execs, s.block)).map_err(|p| message(&p)),
            second,
        )
    });
    let msg = first.expect_err("the user panic must reach the caller");
    assert!(
        msg.contains("user boom 1215 a=true b=true"),
        "payload: {msg}"
    );
    assert_eq!(
        (second.execs, second.block),
        (0, 4),
        "the runtime recovered"
    );
    // Not asserted: whether the parked receiver of the panicking execution was unwound.
    println!("guards live after the user panic: {}", c.live());
}

// A user panic in main while two tasks are parked, with its own payload type: the caller
// gets that payload back (downcast), not a re-wrapped string.
// Fails on a variant that converts non-`CancelUnwind` payloads (e.g. to a message).
#[test]
fn user_panic_payload_type_is_preserved() {
    #[derive(Debug, PartialEq)]
    struct MyPayload(u32);
    let r = within(120, || {
        catch_unwind(AssertUnwindSafe(|| {
            traceforge::verify(config(), || {
                thread::spawn(|| {
                    let _: u32 = traceforge::recv_msg_block();
                });
                thread::spawn(|| {
                    let _: u8 = traceforge::recv_msg_block();
                });
                if traceforge::nondet() {
                    std::panic::panic_any(MyPayload(1215));
                }
            })
        }))
        .map(|_| ())
        .map_err(|p| {
            p.downcast::<MyPayload>()
                .map(|b| *b)
                .map_err(|p| message(&p))
        })
    });
    match r {
        Err(Ok(p)) => assert_eq!(p, MyPayload(1215)),
        Err(Err(m)) => panic!("payload type lost; message: {m}"),
        Ok(()) => panic!("the user panic did not reach the caller"),
    }
}

/// A parked receiver whose wait is wrapped in `catch_unwind`; after catching, it runs `after`
/// (which may yield again), records that it caught, and returns. Main tosses `k` times; every
/// execution ends blocked (the receiver never gets a message), so every execution cancels it.
fn catching_program(c: &Counts, caught: &Arc<AtomicUsize>, k: u32, after: fn()) -> Stats {
    let (c, caught) = (c.clone(), caught.clone());
    traceforge::verify(config(), move || {
        c.assert_none_live();
        let (c1, caught1) = (c.clone(), caught.clone());
        thread::spawn(move || {
            let _outer = c1.guard();
            let r = catch_unwind(AssertUnwindSafe(|| {
                let _inner = c1.guard();
                let _: u32 = traceforge::recv_msg_block();
            }));
            if r.is_err() {
                caught1.fetch_add(1, Ordering::SeqCst);
                after();
            }
        });
        for _ in 0..k {
            let _ = traceforge::nondet();
        }
    })
}

// The user catches the cancel and returns: no hang, inner and outer guards dropped, every
// execution blocked as hand-derived (2^3), and the next run on the same thread is normal.
// Vacuity: `caught` counts the catches; asserted equal to the number of executions.
fn scenario_user_catch_unwind_then_return_does_not_hang_or_corrupt() {
    let c = Counts::default();
    let caught = Arc::new(AtomicUsize::new(0));
    let (c2, k2) = (c.clone(), caught.clone());
    let (s, after) = within(120, move || {
        let s = catching_program(&c2, &k2, 3, || {});
        let after = parked_program(&Counts::default());
        (s, after)
    });
    assert_eq!((s.execs, s.block), (0, 8), "hand-derived");
    assert_eq!(
        caught.load(Ordering::SeqCst),
        8,
        "the receiver caught every cancel"
    );
    assert_eq!(c.live(), 0);
    assert_eq!((after.execs, after.block), (0, 4));
}

// The user catches the cancel and blocks again (a second receive). Expected if supported: no
// hang, hand-derived counts, later executions unaffected (the in-run live-guard check).
// Observed (1fe60fc and the head): the second receive panics inside the callback, before any
// yield (`recv_msg_block` -> `self_loc_comm` -> `execution.rs:366`, no current task).
fn scenario_user_catch_unwind_then_yield_again_does_not_hang_or_corrupt() {
    let c = Counts::default();
    let caught = Arc::new(AtomicUsize::new(0));
    let (c2, k2) = (c.clone(), caught.clone());
    let (s, after) = within(120, move || {
        let s = catching_program(&c2, &k2, 3, || loop {
            let _: u32 = traceforge::recv_msg_block();
        });
        let after = parked_program(&Counts::default());
        (s, after)
    });
    assert_eq!((s.execs, s.block), (0, 8), "hand-derived");
    assert!(caught.load(Ordering::SeqCst) >= 8);
    assert_eq!((after.execs, after.block), (0, 4));
}

// The user catches the cancel and calls a non-yielding TraceForge API (the current thread's
// id) before returning: no hang, counts hand-derived, the runtime recovers.
fn scenario_user_catch_unwind_then_api_call_does_not_hang_or_corrupt() {
    let c = Counts::default();
    let caught = Arc::new(AtomicUsize::new(0));
    let (c2, k2) = (c.clone(), caught.clone());
    let (s, after) = within(120, move || {
        let s = catching_program(&c2, &k2, 3, || {
            let _ = thread::current().id();
        });
        let after = parked_program(&Counts::default());
        (s, after)
    });
    assert_eq!((s.execs, s.block), (0, 8), "hand-derived");
    assert_eq!(caught.load(Ordering::SeqCst), 8);
    assert_eq!(c.live(), 0);
    assert_eq!((after.execs, after.block), (0, 4));
}

/// Parked tasks whose guards call `on_unwind` when dropped by the cancel's unwind.
/// Hand-derived as `catching_program`: 2^3 blocked executions.
fn api_in_destructor(c: &Counts, on_unwind: fn()) -> (Stats, Vec<u32>) {
    let rec: Arc<Mutex<Vec<u32>>> = Default::default();
    let (c, rec2) = (c.clone(), rec.clone());
    let s = traceforge::verify(config(), move || {
        c.assert_none_live();
        let c1 = c.clone();
        thread::spawn(move || {
            let _g = c1.guard_with(on_unwind);
            let _: u32 = traceforge::recv_msg_block();
        });
        let mut v = 0;
        for i in 0..3 {
            v |= (traceforge::nondet() as u32) << i;
        }
        rec2.lock().unwrap().push(v);
    });
    let mut r = rec.lock().unwrap().clone();
    r.sort();
    (s, r)
}

// Destructors that call TraceForge APIs during the cancel's unwind: reading the current
// thread, sending a message to main, and tossing. They must not abort or hang, and the
// exploration must be the one without them (records 0..8 once each, 8 blocked executions):
// events created by a stopped execution's unwind must not leak into later executions.
// Each API in its own run so that a failure names it.
fn scenario_destructor_reading_thread_id_during_unwind() {
    let c = Counts::default();
    let c2 = c.clone();
    let (s, r) = within(120, move || {
        api_in_destructor(&c2, || {
            let _ = thread::current().id();
        })
    });
    assert_eq!((s.execs, s.block), (0, 8));
    assert_eq!(r, (0..8).collect::<Vec<u32>>());
    assert_eq!(c.unwound.load(Ordering::SeqCst), 8);
    assert_eq!(c.live(), 0);
}

/// Sends `5u32` to `to` when dropped during an unwind. The destination is captured before
/// the cancel, so the destructor makes no lookup of the current thread before sending.
struct SendOnUnwind {
    to: thread::ThreadId,
    sent: Arc<AtomicUsize>,
}

impl Drop for SendOnUnwind {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.sent.fetch_add(1, Ordering::SeqCst);
            traceforge::send_msg(self.to, 5u32);
        }
    }
}

// A parked receiver holds a guard that sends to main (id captured by main before spawning)
// during the cancel's unwind. Expected if supported: as `api_in_destructor`, 8 blocked
// executions, records 0..8 once each, and the send attempted in each (`sent == 8`).
fn scenario_destructor_sending_during_unwind() {
    let sent = Arc::new(AtomicUsize::new(0));
    let rec: Arc<Mutex<Vec<u32>>> = Default::default();
    let (sent2, rec2) = (sent.clone(), rec.clone());
    let s = within(120, move || {
        traceforge::verify(config(), move || {
            let main = thread::current().id();
            let sent3 = sent2.clone();
            thread::spawn(move || {
                let _g = SendOnUnwind {
                    to: main,
                    sent: sent3,
                };
                let _: u32 = traceforge::recv_msg_block();
            });
            let mut v = 0;
            for i in 0..3 {
                v |= (traceforge::nondet() as u32) << i;
            }
            rec2.lock().unwrap().push(v);
        })
    });
    let mut r = rec.lock().unwrap().clone();
    r.sort();
    assert_eq!((s.execs, s.block), (0, 8));
    assert_eq!(r, (0..8).collect::<Vec<u32>>());
    assert_eq!(sent.load(Ordering::SeqCst), 8);
}

fn scenario_destructor_tossing_during_unwind() {
    let c = Counts::default();
    let c2 = c.clone();
    let (s, r) = within(120, move || {
        api_in_destructor(&c2, || {
            let _ = traceforge::nondet();
        })
    });
    assert_eq!((s.execs, s.block), (0, 8));
    assert_eq!(r, (0..8).collect::<Vec<u32>>());
    assert_eq!(c.live(), 0);
}

// The cancel under the partitioned driver: four workers each cancel parked tasks in their
// own executions (the case the commit was made for). Counts equal the sequential run and no
// guard leaks across workers.
#[test]
fn parallel_workers_cancel_parked_tasks() {
    let c = Counts::default();
    let rec: Arc<Mutex<Vec<u32>>> = Default::default();
    let (c2, rec2) = (c.clone(), rec.clone());
    let s = within(300, move || {
        let conf = Config::builder()
            .with_seed(0)
            .with_cons_type(traceforge::ConsType::FIFO)
            .with_partitioned_parallelization(true)
            .with_partitioned_num_threads(4)
            .with_warmup(2)
            .with_iterations_until_split(2)
            .with_state_batch_size(1)
            .build();
        traceforge::verify(conf, move || {
            let c3 = c2.clone();
            thread::spawn(move || {
                let _g = c3.guard();
                let _: u32 = traceforge::recv_msg_block();
            });
            let mut v = 0u32;
            for i in 0..7 {
                v |= (traceforge::nondet() as u32) << i;
            }
            traceforge::assume!(!v.is_multiple_of(3));
            rec2.lock().unwrap().push(v);
        })
    });
    // Hand-derived: 128 executions; v % 3 == 0 for 43 values in 0..128 (pruned), the other
    // 85 end blocked on the receiver.
    assert_eq!((s.execs, s.block), (0, 128));
    let mut r = rec.lock().unwrap().clone();
    r.sort();
    assert_eq!(
        r,
        (0..128u32)
            .filter(|v| !v.is_multiple_of(3))
            .collect::<Vec<u32>>()
    );
    assert_eq!(c.made.load(Ordering::SeqCst), 128);
    assert_eq!(c.live(), 0);
}

// --- user code that catches the cancel and runs on; TraceForge calls in destructors --------
//
// These scenarios run in a child process of this test binary (one per test), because a
// panic in a destructor during the unwind aborts the whole process, which would take the
// other tests of the binary with it.

/// Runs `scenario_<name>` in a child process and asserts it succeeded.
fn in_child(name: &str) {
    let exe = std::env::current_exe().unwrap();
    let out = Command::new(exe)
        .args([
            "--exact",
            "child_entry",
            "--nocapture",
            "--test-threads",
            "1",
        ])
        .env("CANCEL_1215_CHILD", name)
        .output()
        .expect("spawn the child");
    let (o, e) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    println!(
        "child {name}: {:?}\n--- stdout\n{o}--- stderr\n{e}---",
        out.status
    );
    assert!(
        out.status.success() && o.contains("CHILD-RAN"),
        "child {name}: {:?}; stderr tail: {}",
        out.status,
        e.lines().rev().take(6).collect::<Vec<_>>().join(" | ")
    );
}

/// The child's entry: does nothing unless `CANCEL_1215_CHILD` names a scenario.
#[test]
fn child_entry() {
    let Ok(name) = std::env::var("CANCEL_1215_CHILD") else {
        return;
    };
    match name.as_str() {
        "return" => scenario_user_catch_unwind_then_return_does_not_hang_or_corrupt(),
        "yield" => scenario_user_catch_unwind_then_yield_again_does_not_hang_or_corrupt(),
        "api" => scenario_user_catch_unwind_then_api_call_does_not_hang_or_corrupt(),
        "d-id" => scenario_destructor_reading_thread_id_during_unwind(),
        "d-send" => scenario_destructor_sending_during_unwind(),
        "d-toss" => scenario_destructor_tossing_during_unwind(),
        other => panic!("unknown scenario {other}"),
    }
    println!("CHILD-RAN");
}

// Catch-and-continue is unsupported (3ebc746's doc). Fails on the head AND on 1fe60fc: after the user
// returns from its `catch_unwind`, the task's own end (TraceForge code in the continuation
// body) runs in the stopped execution and panics (`execution.rs:366` `current()` on
// `Stopped`, via `next_pos`); `verify` panics instead of returning.
#[test]
#[ignore = "pre-existing on 1fe60fc: after the user catches the cancel, the task end panics at execution.rs:366 (no current task)"]
fn user_catch_unwind_then_return() {
    in_child("return");
}

// As above, then the user blocks again (a second receive): the receive panics inside the
// callback, before any yield (no current task in the stopped execution).
#[test]
#[ignore = "pre-existing on 1fe60fc: after the user catches the cancel, the second receive panics inside the callback at execution.rs:366 (no current task)"]
fn user_catch_unwind_then_yield_again() {
    in_child("yield");
}

// As above, then a non-yielding TraceForge call: `thread::current()` panics inside the
// callback (no current task in the stopped execution).
#[test]
#[ignore = "pre-existing on 1fe60fc: after the user catches the cancel, thread::current() panics inside the callback at execution.rs:366 (no current task)"]
fn user_catch_unwind_then_api_call() {
    in_child("api");
}

// Destructors calling TraceForge during the cancel's unwind. Fail on 15acf59 AND 1fe60fc:
// the call panics (no current task in a stopped execution) inside a destructor that runs
// during an unwind, and the process aborts ("panic in a destructor during cleanup").
#[test]
#[ignore = "pre-existing on 1fe60fc: a TraceForge call in a destructor during the cancel unwind panics and aborts the process"]
fn destructor_reading_thread_id_during_unwind() {
    in_child("d-id");
}

// The destination is captured before the cancel; `send_msg` itself then panics in
// `thread_loc_comm` (`execution.rs:366`, no current task) inside the destructor: abort.
#[test]
#[ignore = "pre-existing on 1fe60fc: send_msg (destination captured before the cancel) panics in thread_loc_comm at execution.rs:366 (no current task) inside a destructor during the cancel unwind; the process aborts"]
fn destructor_sending_during_unwind() {
    in_child("d-send");
}

#[test]
#[ignore = "pre-existing on 1fe60fc: a TraceForge call in a destructor during the cancel unwind panics and aborts the process"]
fn destructor_tossing_during_unwind() {
    in_child("d-toss");
}

// The catch-log-rethrow pattern: the user catches the cancel's unwind around a parked
// receive, counts it, and re-raises the same payload (`resume_unwind`). The body must see
// its own payload again and end the function like a return: no panic reaches the caller,
// the guards are dropped, 2^3 blocked executions, and the runtime is reusable.
// Fails on a body that recognises the cancel by anything other than the payload's type
// (e.g. a flag set before the unwind is cleared on catch). Passes on 1fe60fc too (there the
// re-raised payload is generator's `Error::Cancel`). Vacuity: `caught` equals 8.
#[test]
fn user_catch_and_rethrow_is_a_clean_cancel() {
    let c = Counts::default();
    let caught = Arc::new(AtomicUsize::new(0));
    let (c2, k2) = (c.clone(), caught.clone());
    let (s, after) = within(120, move || {
        let c3 = c2.clone();
        let s = traceforge::verify(config(), move || {
            c3.assert_none_live();
            let (c4, k3) = (c3.clone(), k2.clone());
            thread::spawn(move || {
                let _outer = c4.guard();
                let r = catch_unwind(AssertUnwindSafe(|| {
                    let _inner = c4.guard();
                    let _: u32 = traceforge::recv_msg_block();
                }));
                if let Err(p) = r {
                    k3.fetch_add(1, Ordering::SeqCst);
                    std::panic::resume_unwind(p);
                }
            });
            for _ in 0..3 {
                let _ = traceforge::nondet();
            }
        });
        (s, parked_program(&Counts::default()))
    });
    assert_eq!((s.execs, s.block), (0, 8), "hand-derived");
    assert_eq!(caught.load(Ordering::SeqCst), 8);
    assert_eq!(c.made.load(Ordering::SeqCst), 16);
    assert_eq!(c.live(), 0);
    assert_eq!((after.execs, after.block), (0, 4));
}
