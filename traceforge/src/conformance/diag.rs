//! Redundancy diagnostics of an export (`--observe`, `--diag-cone`, `--diag-graph`), off by
//! default. Each reads every completed graph the export writes a line for, keeps run totals, and
//! prints them to stderr after the run; the summary file is not touched.
//!
//! - `--observe A,B`: the number of distinct summary lines the run would write with the threads
//!   `A`, `B` visible as well, daemons allowed (the roles check is not applied to them). The
//!   caller renders the line; without a renderer, the summary's `Debug` form is counted.
//! - `--diag-cone`: per run, the number of distinct canonical graphs restricted to the porf-past
//!   of the visible events, and the mean over graphs of the fraction of events outside it.
//! - `--diag-graph`: per graph, the number of nondet events (`CToss`, `Choice`) and the number
//!   of receives of each invisible thread, printed as histograms (value: graphs).
//! - `--diag-set`: the number of distinct canonical graphs (`canon.rs`, all events) and an order-independent
//!   digest of that set (the wrapping sum of their 128-bit hashes), so two runs can be shown to explore the same set.
//!
//! A graph the canonical form cannot key (a label names a thread no `TCreate` spawned, reachable only through
//! `thread::construct_thread_id`) is counted as "without a form" by `--diag-set` and `--diag-cone`, not hashed.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Mutex, OnceLock};

use crate::conformance::canon::CanonicalGraph;
use crate::conformance::compact::CompactSummary;
use crate::conformance::morphism::CompleteExecution;
use crate::conformance::obs::{is_visible, wobs};
use crate::event::Event;
use crate::event_label::LabelEnum;
use crate::exec_graph::ExecutionGraph;
use crate::vector_clock::VectorClock;

/// What to measure; all off by default.
#[derive(Clone, Debug, Default)]
pub(crate) struct DiagOpts {
    pub(crate) observe: Vec<String>,
    pub(crate) cone: bool,
    pub(crate) graph: bool,
    pub(crate) set: bool,
}

impl DiagOpts {
    pub(crate) fn any(&self) -> bool {
        !self.observe.is_empty() || self.cone || self.graph || self.set
    }
}

static OPTS: OnceLock<DiagOpts> = OnceLock::new();
static ACC: Mutex<Option<Acc>> = Mutex::new(None);

#[derive(Default)]
struct Acc {
    graphs: u64,
    observed: HashSet<u128>,
    observe_refused: u64,
    cones: HashSet<u128>,
    outside: f64,
    nondet: BTreeMap<u64, u64>,
    receives: BTreeMap<String, BTreeMap<u64, u64>>,
    full: HashSet<u128>,
    set_refused: u64,
    cone_refused: u64,
}

/// Turns the diagnostics on for this process (a no-op when none is asked for).
pub(crate) fn set(opts: DiagOpts) {
    if opts.any() && OPTS.set(opts).is_ok() {
        *ACC.lock().unwrap_or_else(|e| e.into_inner()) = Some(Acc::default());
    }
}

fn hash128(s: &str) -> u128 {
    let mut a = DefaultHasher::new();
    s.hash(&mut a);
    let mut b = DefaultHasher::new();
    1u8.hash(&mut b);
    s.hash(&mut b);
    (u128::from(a.finish()) << 64) | u128::from(b.finish())
}

/// The line the export would write for a summary under a visible set, if it writes one.
pub(crate) type LineOf<'a> = &'a dyn Fn(&CompactSummary, &[String]) -> Option<String>;

/// One completed graph whose line the export writes.
pub(crate) fn at_completion(g: &ExecutionGraph, visible: &[String], line_of: Option<LineOf<'_>>) {
    let Some(o) = OPTS.get() else { return };
    let observed = (!o.observe.is_empty()).then(|| {
        let mut v = visible.to_vec();
        for n in &o.observe {
            if !v.contains(n) {
                v.push(n.clone());
            }
        }
        let exec = CompleteExecution::assume_finished_at_gate(g);
        let s = wobs(g, &v)
            .ok()
            .and_then(|w| CompactSummary::of(exec, w, &v).ok())?;
        let line = match line_of {
            Some(f) => f(&s, &v)?,
            None => format!("{:?}", (&s.sig, &s.ord)),
        };
        Some(hash128(&line))
    });
    let cone = o.cone.then(|| {
        let mut clock = VectorClock::new();
        let (mut total, mut inside) = (0u64, 0u64);
        for tid in g.thread_ids() {
            let n = g.thread_size(tid) as u32;
            total += u64::from(n);
            if let Some(last) = (0..n)
                .rev()
                .map(|i| Event::new(tid, i))
                .find(|&e| is_visible(g, e, visible))
            {
                clock.update(&g.porf(last));
            }
        }
        for tid in g.thread_ids() {
            let n = g.thread_size(tid) as u64;
            inside += clock.get(tid).map_or(0, |i| (u64::from(i) + 1).min(n));
        }
        let outside = if total == 0 {
            0.0
        } else {
            (total - inside) as f64 / total as f64
        };
        let form = CanonicalGraph::identifiable(g, visible, Some(&clock))
            .then(|| CanonicalGraph::of_within(g, visible, Some(&clock)).ok())
            .flatten();
        (form.map(|f| hash128(&format!("{f:?}"))), outside)
    });
    // `None` inside: the canonical form cannot identify a thread the graph names (counted, not hashed).
    let full = o.set.then(|| {
        CanonicalGraph::identifiable(g, visible, None)
            .then(|| CanonicalGraph::of(g, visible).ok())
            .flatten()
            .map(|f| hash128(&format!("{f:?}")))
    });
    let per = o.graph.then(|| {
        let mut nondet = 0u64;
        let mut receives = Vec::new();
        for tid in g.thread_ids() {
            let name = g
                .thread_name(tid)
                .map_or_else(|| format!("{tid:?}"), str::to_owned);
            let invisible = !visible.contains(&name);
            let mut r = 0u64;
            for i in 0..g.thread_size(tid) as u32 {
                match g.label(Event::new(tid, i)) {
                    LabelEnum::CToss(_) | LabelEnum::Choice(_) => nondet += 1,
                    LabelEnum::RecvMsg(_) => r += 1,
                    _ => {}
                }
            }
            if invisible {
                receives.push((name, r));
            }
        }
        (nondet, receives)
    });
    let mut acc = ACC.lock().unwrap_or_else(|e| e.into_inner());
    let acc = acc
        .as_mut()
        .expect("conformance: diagnostics set without an accumulator");
    acc.graphs += 1;
    match full {
        Some(Some(h)) => {
            acc.full.insert(h);
        }
        Some(None) => acc.set_refused += 1,
        None => {}
    }
    match observed {
        Some(Some(k)) => {
            acc.observed.insert(k);
        }
        Some(None) => acc.observe_refused += 1,
        None => {}
    }
    if let Some((h, outside)) = cone {
        match h {
            Some(h) => {
                acc.cones.insert(h);
            }
            None => acc.cone_refused += 1,
        }
        acc.outside += outside;
    }
    if let Some((nondet, receives)) = per {
        *acc.nondet.entry(nondet).or_default() += 1;
        for (name, r) in receives {
            *acc.receives.entry(name).or_default().entry(r).or_default() += 1;
        }
    }
}

fn histogram(h: &BTreeMap<u64, u64>) -> String {
    h.iter()
        .map(|(v, n)| format!("{v}:{n}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The run's totals, one `diag:` line each (none when no diagnostic is on); the caller prints
/// them to stderr.
pub(crate) fn report() -> Vec<String> {
    let mut out = Vec::new();
    let Some(o) = OPTS.get() else { return out };
    let acc = ACC.lock().unwrap_or_else(|e| e.into_inner());
    let Some(acc) = acc.as_ref() else { return out };
    out.push(format!("diag: graphs {}", acc.graphs));
    if !o.observe.is_empty() {
        out.push(format!(
            "diag: observe {}: distinct lines {} (graphs without a line {})",
            o.observe.join(","),
            acc.observed.len(),
            acc.observe_refused
        ));
    }
    if o.set {
        let digest = acc.full.iter().fold(0u128, |a, h| a.wrapping_add(*h));
        out.push(format!(
            "diag: set: distinct canonical graphs {}; digest {digest:032x} (graphs without a form {})",
            acc.full.len(),
            acc.set_refused
        ));
    }
    if o.cone {
        let mean = if acc.graphs == 0 {
            0.0
        } else {
            acc.outside / acc.graphs as f64
        };
        out.push(format!(
            "diag: cone: distinct canonical graphs in the porf-past of the visible events {}; \
             mean fraction of events outside {mean:.4} (graphs without a form {})",
            acc.cones.len(),
            acc.cone_refused
        ));
    }
    if o.graph {
        out.push(format!(
            "diag: nondet events per graph (value:graphs) {}",
            histogram(&acc.nondet)
        ));
        for (name, h) in &acc.receives {
            out.push(format!(
                "diag: receives of {name} per graph (value:graphs) {}",
                histogram(h)
            ));
        }
    }
    out
}
