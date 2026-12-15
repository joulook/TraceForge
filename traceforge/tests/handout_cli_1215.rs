//! Developer tests for 15acf59 (hand-out of the current queue) and 6742965 (iteration-limit
//! close), through the CLI at its default partitioned sizes (warmup 100, split interval 100,
//! batch 1): `count` and `export` with `--threads 1, 2, 4, 8` give the same execution and
//! blocked counts and the same summary file bytes as the sequential run.
//!
//! The programs have hundreds to thousands of executions, so the partitioned runs pass the
//! warmup and split many times. They hold no `ThreadId` values, so the sequential export is a
//! byte reference (as in `stream_partitioned.rs`). Hand-derived counts per variant:
//! - `bits10`: `v` sends itself 10 tossed bits: 1024 complete, 0 blocked (forward revisits only).
//! - `prune10`: as `bits10`, then `assume` at least 4 of the 10 bits are set: 848 complete
//!   (sum over k = 4..10 of C(10, k) = 1024 - 176), the 176 others pruned.
//! - `block9`: `v` tosses 9 bits and sends them; `h` sends `v` one more message only if its
//!   own toss is set; `v` receives one message from `h`'s tag: 512 complete, 512 blocked.
//! - `recv`: three senders send `v` one tossed bit each; `v` receives three messages then
//!   tosses 5 bits: 6 orders x 8 sender bit triples x 32 = 1536 complete.
mod wg_common;

use std::sync::Arc;

use traceforge::program::{run_cli, Program};
use wg_common::*;

const TAG_H: u32 = 1215;

fn body(variant: &str) {
    match variant {
        "bits10" | "prune10" => {
            let prune = variant == "prune10";
            named("v", move || {
                let mut n = 0;
                for _ in 0..10 {
                    let b = traceforge::nondet();
                    n += b as u32;
                    traceforge::send_msg(me(), b as u32);
                }
                if prune {
                    traceforge::assume!(n >= 4);
                }
            });
        }
        "block9" => {
            let v = named("v", || {
                for _ in 0..9 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
                let _: u32 = traceforge::recv_tagged_msg_block(|_, t| t == Some(TAG_H));
            });
            let tv = v.thread().id();
            named("h", move || {
                if traceforge::nondet() {
                    traceforge::send_tagged_msg(tv, TAG_H, 1u32);
                }
            });
        }
        "recv" => {
            let v = named("v", || {
                let mut got = Vec::new();
                for _ in 0..3 {
                    let m: u32 = traceforge::recv_msg_block();
                    got.push(m);
                }
                for _ in 0..5 {
                    traceforge::send_msg(me(), traceforge::nondet() as u32);
                }
            });
            let tv = v.thread().id();
            for i in 0..3u32 {
                named(&format!("s{i}"), move || {
                    let b = traceforge::nondet() as u32;
                    traceforge::send_msg(tv, 10 * i + b);
                });
            }
        }
        other => panic!("unknown variant {other}"),
    }
}

fn visible(a: &[String]) -> Vec<String> {
    let v: &[&str] = match a.first().map(String::as_str) {
        Some("block9") => &["h", "v"],
        Some("recv") => &["s0", "s1", "s2", "v"],
        _ => &["v"],
    };
    v.iter().map(|s| s.to_string()).collect()
}

fn program() -> Program<'static> {
    Program {
        visible: &visible,
        spec: &|a| {
            let v = a.first().cloned().unwrap_or_default();
            Arc::new(move || body(&v))
        },
        imp: &|a| {
            let v = a.first().cloned().unwrap_or_default();
            Arc::new(move || body(&v))
        },
    }
}

fn cli(args: &[&str]) -> (String, u8) {
    let a: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let (t, c) = run_cli(&program(), &a);
    println!("run_cli {args:?}: exit {c}\n{t}---");
    (t, c)
}

/// `execs=<c> blocked=<b>` from `count`.
fn count(variant: &str, threads: Option<&str>) -> String {
    let mut a = vec!["count", "spec"];
    if let Some(n) = threads {
        a.extend_from_slice(&["--threads", n]);
    }
    a.extend_from_slice(&["--", variant]);
    let (t, c) = cli(&a);
    assert_eq!(c, 0, "{variant} {threads:?}: {t}");
    t.lines()
        .find(|l| l.starts_with("execs="))
        .unwrap_or_else(|| panic!("no counts: {t}"))
        .to_owned()
}

fn export(variant: &str, threads: Option<&str>) -> Vec<u8> {
    let d = scratch();
    let out = d.join("summary.jsonl");
    let mut a = vec!["export", "spec", "--out", out.to_str().unwrap()];
    if let Some(n) = threads {
        a.extend_from_slice(&["--threads", n]);
    }
    a.extend_from_slice(&["--", variant]);
    let (t, c) = cli(&a);
    assert_eq!(c, 0, "{variant} {threads:?}: {t}");
    let raw = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_dir_all(&d);
    raw
}

fn same_as_sequential(variant: &str, hand: &str) {
    let seq = count(variant, None);
    assert_eq!(seq, hand, "{variant}: hand-derived sequential counts");
    let seq_bytes = export(variant, None);
    assert!(
        seq_bytes.len() > 100,
        "{variant}: fixture summary is not trivial"
    );
    for n in ["1", "2", "4", "8"] {
        assert_eq!(
            count(variant, Some(n)),
            seq,
            "{variant} --threads {n}: counts"
        );
        assert!(
            export(variant, Some(n)) == seq_bytes,
            "{variant} --threads {n}: summary bytes"
        );
    }
}

// Forward revisits only: before 15acf59 the partitioned run never spawned a task here; now the
// hand-out splits the root's current queue. Vacuity: the hand-out itself is shown to happen
// on this shape by the white-box test `forward_only_program_hands_out_current_queue_to_idle_workers`.
#[test]
fn cli_forward_only_bits_equal_sequential() {
    same_as_sequential("bits10", "execs=1024 blocked=0");
}

// Pruned executions at chunk boundaries (every 100 executions) at every pool size.
#[test]
fn cli_pruned_equal_sequential() {
    same_as_sequential("prune10", "execs=848 blocked=176");
}

// Blocked executions at chunk boundaries at every pool size.
#[test]
fn cli_blocked_equal_sequential() {
    same_as_sequential("block9", "execs=512 blocked=512");
}

// Backward revisits (receives from three senders) plus forward ones after them.
#[test]
fn cli_receives_equal_sequential() {
    same_as_sequential("recv", "execs=1536 blocked=0");
}
