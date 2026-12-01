//! `Registry` (feat/e5-valuehash): the value-hasher registry, tested on fresh local registries
//! (the process-global `REGISTRY` is never touched here).
//!
//! Contract: a registration before the set is built lands in the set; a registration after it
//! is published panics with "after the first value key" without poisoning the registry; a
//! registration racing the build either lands in the set or panics — never returns normally
//! with its type missing from the published set.

use super::*;
use std::any::TypeId;
use std::sync::mpsc;
use std::time::Duration;

#[derive(Hash)]
struct X(#[allow(dead_code)] u32);
#[derive(Hash)]
struct Y;

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() {
        s.clone()
    } else if let Some(s) = e.downcast_ref::<&str>() {
        (*s).to_owned()
    } else {
        "<non-string panic>".to_owned()
    }
}

/// Registered before the first lookup: in the set, with its std `Hash`; one entry more than the
/// fixed set. A second lookup returns the same set.
#[test]
fn rg_register_then_get_includes_the_type() {
    let reg = Registry::new();
    reg.register::<X>();
    let set = reg.get_with(fixed_hashers, || ());
    assert_eq!(set.len(), fixed_hashers().len() + 1);
    let f = set.get(&TypeId::of::<X>()).expect("registry: X in the set");
    let v = X(7);
    let mut expected = DefaultHasher::new();
    v.hash(&mut expected);
    let mut actual = DefaultHasher::new();
    f(&v, &mut actual);
    assert_eq!(actual.finish(), expected.finish());
    let again = reg.get_with(
        || panic!("registry: built twice"),
        || panic!("registry: between twice"),
    );
    assert!(std::ptr::eq(set, again));
}

/// A type of the fixed set registered: no extra entry.
#[test]
fn rg_fixed_type_adds_no_entry() {
    let reg = Registry::new();
    reg.register::<u64>();
    reg.register::<X>();
    reg.register::<X>();
    let set = reg.get_with(fixed_hashers, || ());
    assert_eq!(set.len(), fixed_hashers().len() + 1);
    assert!(set.contains_key(&TypeId::of::<u64>()) && set.contains_key(&TypeId::of::<X>()));
}

/// After the set is published: every registration panics naming the rule (the second one too,
/// so the first did not poison the lock), and the set is unchanged.
#[test]
fn rg_get_then_register_panics_without_poisoning() {
    let reg = Registry::new();
    let set = reg.get_with(fixed_hashers, || ());
    let n = set.len();
    for k in 0..3 {
        let e = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| reg.register::<Y>()))
            .expect_err("registry: a late registration returned");
        let m = panic_text(e);
        assert!(
            m.contains("after the first value key"),
            "registry: late call {k}: {m}"
        );
        assert!(
            !reg.registered.is_poisoned(),
            "registry: poisoned after late call {k}"
        );
    }
    let set = reg.get_with(fixed_hashers, || ());
    assert_eq!(set.len(), n);
    assert!(!set.contains_key(&TypeId::of::<Y>()));
}

/// The publication window: inside `between` (registrations read, set not yet published) a
/// thread calls `register::<X>()`; `between` waits until the thread is about to call and then
/// gives it 100 ms before returning, without joining. After `get_with` returns the thread is
/// joined: if it returned normally X must be in the published set (no silent loss); if it
/// panicked the message names the rule and X is not in the set. Repeated 5 times on fresh
/// registries. Fails with a lock released before `between` (the old window).
#[test]
fn rg_registration_in_the_publication_window_is_never_lost() {
    for round in 0..5 {
        let reg = Registry::new();
        reg.register::<Y>();
        std::thread::scope(|s| {
            let mut handle = None;
            let set = reg.get_with(fixed_hashers, || {
                let (tx, rx) = mpsc::channel();
                let reg = &reg;
                handle = Some(s.spawn(move || {
                    tx.send(()).unwrap();
                    reg.register::<X>();
                }));
                rx.recv().unwrap();
                std::thread::sleep(Duration::from_millis(100));
            });
            assert!(
                set.contains_key(&TypeId::of::<Y>()),
                "registry: round {round}: Y lost"
            );
            let has_x = set.contains_key(&TypeId::of::<X>());
            match handle.take().unwrap().join() {
                Ok(()) => assert!(
                    has_x,
                    "registry: round {round}: register::<X> returned normally but X is not in the \
                     published set (a silent loss)"
                ),
                Err(e) => {
                    let m = panic_text(e);
                    assert!(
                        m.contains("after the first value key"),
                        "registry: round {round}: {m}"
                    );
                    assert!(
                        !has_x,
                        "registry: round {round}: X panicked but is in the set"
                    );
                }
            }
            assert!(
                !reg.registered.is_poisoned(),
                "registry: round {round}: poisoned"
            );
        });
    }
}
