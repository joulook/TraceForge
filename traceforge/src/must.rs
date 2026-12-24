use crate::conformance::probe::{NondetValue, Offer, ProbeCtx};
use crate::cons::Consistency;
use crate::event::Event;
use crate::exec_graph::{ExecutionGraph, RecvLike};
use crate::exec_pool::ExecutionPool;
use crate::future::PollerMsg;
use crate::loc::{CommunicationModel, Loc, WakeMsg};
use crate::revisit::{Revisit, RevisitEnum, RevisitPlacement};
use crate::runtime::failure::init_panic_hook;
use crate::runtime::task::TaskId;
use crate::telemetry::{Recorder, Telemetry};
use crate::vector_clock::VectorClock;
use crate::{event_label::*, ExecutionState, MonitorAcceptorFn, MonitorCreateFn};
use crate::{replay as REPLAY, Val};
use crate::{Config, ExplorationMode, SchedulePolicy, Stats};
use log::{debug, info, trace, warn};
use rand::distr::Distribution;
use rand::seq::IndexedRandom;
use rand::{RngExt, SeedableRng};
use rand_pcg::Pcg64Mcg;

use core::panic;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

use crate::msg::Message;
use crate::thread::{main_thread_id, ThreadId};

#[cfg(feature = "symbolic")]
use crate::symbolic::SymbolicSolver;

use crate::monitor_types::{EndCondition, ExecutionEnd, Monitor, MonitorResult};
use std::any::TypeId;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::Write;

const EXECS: &str = "execs";
const BLOCKED: &str = "blocked";
/// B9: executions whose failed assertions are all outside main (under `--assertions-as-err`).
const ASSERTS: &str = "assert_execs";
const EXECS_EST: &str = "execs_est";

macro_rules! cast {
    ($target: expr, $pat: path) => {{
        if let $pat(a) = $target {
            a
        } else {
            std::io::stderr().flush().unwrap();
            panic!("mismatch variant when cast to {}", stringify!($pat));
        }
    }};
}

type RQueue = BTreeMap<usize, Vec<RevisitEnum>>;
type StateStack = Vec<MustState>;

#[derive(Default, Clone, Serialize, Deserialize)]
pub struct MustState {
    graph: ExecutionGraph,
    rqueue: RQueue,
    /// `P4-GATED` G2: the gated checker's carried pair ⟨M, c⟩, one slot per
    /// state. It moves with the state through `push_state`/`try_pop_state`
    /// (a revisited execution starts from a fresh default — the paper's
    /// `ln:greset`), is shared by the state's forward pops, and is validated
    /// at the point of use. Not serialized; copied by `Clone` (snapshots).
    #[serde(skip)]
    pub(crate) conf_carry: std::cell::RefCell<crate::conformance::gated::Carry>,
}

impl MustState {
    fn new() -> Self {
        Self {
            graph: ExecutionGraph::new(),
            rqueue: RQueue::new(),
            conf_carry: Default::default(),
        }
    }
}

thread_local! {
    /// This thread local variable stores the Must that is being used by the current
    /// thread's exploration. At present this is only used by the panic handler.
    ///
    /// The rest of the code gets Must by either calling ExecutionState::with(|s| s.must)
    /// or by just passing an Rc<RefCell<Must>> up and down the call stack.
    /// However, those don't work with the panic handler.
    ///
    /// In the future, we probably should change the code more so that Must is just
    /// a thread local static RefCell<Option<Must>>, and it's never passed up and
    /// down the stack anywhere, and is not stored inside ExecutionState either.
    ///
    /// Notes:
    /// 1. All must exploration happens on a single OS thread, even though Must presents
    /// the illusion of multiple threads.
    /// 2. However, during unit testing, Rust runs all tests on different threads at
    /// the same time concurrently, which means that this cannot be static, and
    /// we need to strictly avoid any kind of storage which is global such as
    /// passing Must into the panic handler.
    static CURRENT_MUST: RefCell<Option<Rc<RefCell<Must>>>> = const { RefCell::new(None) };
}

/// Information about the monitor
pub(crate) struct MonitorInfo {
    /// The thread id of the monitor
    pub thread_id: ThreadId,
    /// Packages up the sender and receiver in a message whose type is right for the monitor.
    pub create_fn: MonitorCreateFn,
    /// Returns true if the monitor accepts this message.
    pub acceptor_fn: MonitorAcceptorFn,
    /// The monitor's struct.
    /// This uses an Arc<Mutex<_>> to hold the monitor because the monitor's data will be
    /// used both inside the monitor thread (to receive messages) and at the end of the
    /// execution (from the Must thread). Only one of these accesses can be happening at once
    /// so we could have just used unsafe to share the data, but using Arc<Mutex<_>> shows
    /// the compiler that we are not doing anything that's ultimately unsafe
    pub monitor_struct: Arc<Mutex<dyn Monitor>>,
}

type ExecutionGraphEnqueuePair = (Arc<Mutex<VecDeque<Option<ExecutionGraph>>>>, Arc<Condvar>);

// No getters so that the borrow checker does not get confused
pub(crate) struct Must {
    states: StateStack,
    current: MustState,
    replay_info: REPLAY::ReplayInformation,
    checker: Consistency,
    pub config: Config,
    monitors: BTreeMap<ThreadId, MonitorInfo>,
    rng: Pcg64Mcg,
    stop: bool,
    threshold: Option<crate::ThresholdStop>,
    pub(crate) threshold_cancel: Option<Arc<crate::parallel_verify::CancelToken>>,
    warn_limit: usize,
    pqueue: Option<ExecutionGraphEnqueuePair>,
    pub telemetry: Telemetry,
    published_values: BTreeMap<(ThreadId, TypeId), Val>,
    pub started_at: Instant,

    // Named nondeterministic choice support
    // Per-choice-name thread indexing: each choice name has independent thread indices
    // Frozen mapping used to ensure consistent thread indices across all executions.
    // Keys are origination_vecs (spawn lineage paths) which are stable across executions,
    // unlike ThreadIds which can change when scheduling decisions differ.
    pub(crate) frozen_thread_index_map: Option<HashMap<String, HashMap<Vec<u32>, usize>>>,
    // Current execution's mapping (built during first execution, then copied from frozen)
    // Map: choice_name -> (origination_vec -> thread_idx)
    pub(crate) thread_index_map: HashMap<String, HashMap<Vec<u32>, usize>>,
    // Next available index for each choice name
    pub(crate) next_thread_index: HashMap<String, usize>,
    // Per-execution counters: (choice_name, thread_idx) -> occurrence count
    pub(crate) choice_occurrence_counters: HashMap<(String, usize), usize>,
    #[cfg(feature = "symbolic")]
    // Solver for the symbolic constraints in the current execution.
    symbolic_solver: SymbolicSolver,
    // Cache for global named choices: once resolved, the same value is returned for all threads
    pub(crate) global_named_choices: HashMap<String, bool>,
    // Maximum number of events across all complete (non-blocked) execution graphs
    max_graph_events: usize,
    // Probe mode (conformance): when set, choice points are recorded as offers
    // and their threads parked instead of the choice being committed. `None`
    // for every ordinary verification run, which leaves all probe hooks inert.
    probe: Option<ProbeCtx>,
    // Conformance mode (conf-plan.md §3 item 1, §4): the outer run's gate
    // state — the specification program, the carried `H`, the report sink.
    // `None` for every ordinary verification run, which leaves every gate
    // inert. Boxed because `ConfCtx` holds a whole `ExecutionGraph` as `H`,
    // and an inline `Option<ConfCtx>` would grow `Must` by that much for
    // every existing TraceForge user.
    conf: Option<Box<crate::conformance::ctx::ConfCtx>>,
}

#[cfg(test)]
thread_local! {
    /// `P4-MIXED` M6: executions begun on this thread (see `begin_execution`).
    pub(crate) static EXECUTIONS_BEGUN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// `MIN-ENGINES` E1-1, test builds only: how many times this thread took the
// selector branch at either scheduling site — the tester's counting test that
// a plain-scheduled run never does (`selector_picks_for_test`).
#[cfg(test)]
thread_local! {
    static SELECTOR_PICKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn selector_picks_bump() {
    SELECTOR_PICKS.with(|c| c.set(c.get() + 1));
}

/// `MIN-ENGINES` E1-1, test builds only: the thread's selector-branch count.
#[cfg(test)]
pub(crate) fn selector_picks_for_test() -> usize {
    SELECTOR_PICKS.with(|c| c.get())
}

/// `MIN-ENGINES` E1-1, test builds only: reset the thread's count.
#[cfg(test)]
pub(crate) fn reset_selector_picks_for_test() {
    SELECTOR_PICKS.with(|c| c.set(0));
}

// `MIN-ENGINES` E2-4, test builds only: how many times this thread took the
// context box out at a gate (`conf_gate_at`, `conf_revisit_gate`) and how many
// times it cloned a backward revisit's outgoing carry — the tester's evidence
// that a plain-scheduled run does neither at a growing gate.
#[cfg(test)]
thread_local! {
    static GATE_TAKES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static CARRY_CLONES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn gate_takes_bump() {
    GATE_TAKES.with(|c| c.set(c.get() + 1));
}

#[cfg(test)]
fn carry_clones_bump() {
    CARRY_CLONES.with(|c| c.set(c.get() + 1));
}

/// `MIN-ENGINES` E2-4, test builds only: the thread's gate box takes.
#[cfg(test)]
pub(crate) fn gate_takes_for_test() -> usize {
    GATE_TAKES.with(|c| c.get())
}

/// `MIN-ENGINES` E2-4, test builds only: the thread's carry clones.
#[cfg(test)]
pub(crate) fn carry_clones_for_test() -> usize {
    CARRY_CLONES.with(|c| c.get())
}

/// `MIN-ENGINES` E2-4, test builds only: reset both counts.
#[cfg(test)]
pub(crate) fn reset_gate_counts_for_test() {
    GATE_TAKES.with(|c| c.set(0));
    CARRY_CLONES.with(|c| c.set(0));
}

impl Must {
    pub(crate) fn new(conf: Config, replay_mode: bool) -> Self {
        let seed = conf.seed;
        if conf.schedule_policy == SchedulePolicy::Arbitrary
            || conf.mode == ExplorationMode::Estimation
        {
            info!("Random schedule seed: {:?}", seed);
        }
        let telemetry = Telemetry::new(conf.keep_per_execution_coverage);
        let _ = telemetry.register_counter(&EXECS.to_owned());
        let _ = telemetry.register_counter(&BLOCKED.to_owned());
        let _ = telemetry.register_histogram(&EXECS_EST.to_owned());

        Self {
            states: Vec::new(),
            current: MustState::new(),
            replay_info: REPLAY::ReplayInformation::new(conf.clone(), replay_mode),
            checker: Consistency {},
            config: conf,
            monitors: BTreeMap::new(),
            rng: Pcg64Mcg::seed_from_u64(seed),
            stop: false,
            threshold: None,
            threshold_cancel: None,
            warn_limit: 1,
            pqueue: None,
            telemetry,
            published_values: BTreeMap::new(),
            started_at: Instant::now(),
            frozen_thread_index_map: None,
            thread_index_map: HashMap::new(),
            next_thread_index: HashMap::new(),
            choice_occurrence_counters: HashMap::new(),
            #[cfg(feature = "symbolic")]
            symbolic_solver: SymbolicSolver::new(),
            global_named_choices: HashMap::new(),
            max_graph_events: 0,
            probe: None,
            conf: None,
        }
    }

    /// A `Must` whose graph is `graph` rather than empty.
    ///
    /// Re-executing the program against it replays the events it already
    /// contains (handlers detect this by graph containment) and takes fresh
    /// decisions past its frontier — the same lifecycle an execution follows
    /// after a backward revisit.
    pub(crate) fn with_initial_graph(conf: Config, graph: ExecutionGraph) -> Self {
        let mut must = Self::new(conf, false);
        must.current.graph = graph;
        must
    }

    /// Put this `Must` into probe mode (conformance). See
    /// [`crate::conformance::probe`].
    pub(crate) fn enable_probe(&mut self) {
        // §9's predicate, through the shared function. This call site used to
        // write out four of the seven exclusions by hand; the missing three —
        // symbolic, both parallel modes, and the two predetermined maps — went
        // unnoticed until review round 1 of S4 counted them against §9.
        crate::conformance::assert_config_in_scope(&self.config, "probe");
        self.probe = Some(ProbeCtx::new());
    }

    /// Put this `Must` into conformance mode: this is the **outer** run, the
    /// one that explores the implementation and calls the gate.
    ///
    /// §3 item 8 words this as "`Must::new`: re-assert the §9 config predicate
    /// when `conf.is_some()`". `conf` cannot be set at `new` time — the
    /// context owns the specification program and a probe worker — so the
    /// assertion lives at the point conformance is actually switched on, which
    /// is the same shape `enable_probe` uses and gives the same guarantee: no
    /// `Must` ever has `conf` set without the predicate having run.
    ///
    /// The engine name comes from the context's mode, so §5.4's precheck and
    /// §7.3's triage say what they are rather than all three claiming to be
    /// "conformance" (S5, blocked item **E**).
    pub(crate) fn enable_conformance(&mut self, ctx: crate::conformance::ctx::ConfCtx) {
        crate::conformance::assert_config_in_scope(&self.config, ctx.mode().engine_label());
        // §3 item 4: conformance sets this internally. A visible error must not
        // end the run — the search has to carry on and report every
        // non-conforming execution, not just the first.
        self.config.keep_going_after_error = true;
        self.conf = Some(Box::new(ctx));
    }

    /// `SVERIFY-P` I3-2: `enable_conformance` for the partitioned stateful
    /// checker's contexts (`ConfMode::EnumeratePartitioned` only): the same
    /// body under the second scope predicate, which admits this `Must`'s
    /// `partitioned_parallelization` and refuses everything the first refuses.
    pub(crate) fn enable_conformance_partitioned(
        &mut self,
        ctx: crate::conformance::ctx::ConfCtx,
    ) {
        assert!(
            matches!(
                ctx.mode(),
                crate::conformance::ctx::ConfMode::EnumeratePartitioned
                    | crate::conformance::ctx::ConfMode::CFirstOuterPartitioned
            ),
            "conformance: enable_conformance_partitioned takes a partitioned checker's mode only \
             (SVERIFY-P I3-2, P-S)"
        );
        crate::conformance::assert_config_in_scope_partitioned(
            &self.config,
            ctx.mode().engine_label(),
        );
        self.config.keep_going_after_error = true;
        self.conf = Some(Box::new(ctx));
    }

    /// Take the current graph out of this `Must`, leaving it empty.
    pub(crate) fn take_graph(&mut self) -> ExecutionGraph {
        std::mem::take(&mut self.current.graph)
    }

    /// Reject an operation that conformance mode does not support.
    ///
    /// Conformance v1 is scoped to the fragment the paper proves things about
    /// (`conf-plan.md` §1/§9); `inbox`, `sample`, predetermined named choices
    /// and symbolic evaluation are outside it. Meeting one means the program
    /// is not a valid input, and continuing would silently commit a choice the
    /// search never sees — or, on the implementation side, explore behaviour
    /// the theorem says nothing about.
    ///
    /// **This fires on both engines, and used to fire on only one.** It was
    /// `probe_reject`, testing `probe.is_some()`, which left §9's "primary"
    /// layer inert on the **outer conformance run** — the very layer §9
    /// describes as "these arrive through API calls no config can see".
    /// Renamed and widened, because a guard that only watches the
    /// specification lets an implementation program use an inbox, `sample`, a
    /// `TotalOrder` channel or a monitor and still receive a conformance
    /// verdict.
    ///
    /// It stays inert on the `install*` paths regardless of this change:
    /// `probe_install` bypasses handler entry entirely, so these guards are
    /// not on its path in any configuration. Scope there is enforced when the
    /// offer is *produced*.
    ///
    /// **Three engines carry a `ConfCtx`, and the message used to know only
    /// two of them** (S5, blocked item **E**). §9 names the err-freedom
    /// precheck as a third engine the guards are armed in; §5.4 specified the
    /// precheck with conformance off, which left them inert there. The
    /// resolution gives the precheck a gate-disabled `ConfCtx`, so
    /// `conf.is_some()` is already true and the *condition* above needs
    /// nothing added — what it needed was the engine's own name, so that an
    /// out-of-scope specification is rejected *here*, with §9's message,
    /// rather than later by the probe with a different one.
    pub(crate) fn reject_out_of_scope(&self, what: &str) {
        if self.probe.is_some() || self.conf.is_some() {
            let engine = if self.probe.is_some() {
                "probe"
            } else {
                self.conf
                    .as_ref()
                    .map(|c| c.mode().engine_label())
                    .unwrap_or("conformance")
            };
            panic!(
                "{engine}: `{what}` is outside conformance scope (conf-plan.md §9); \
                 the program may not use it"
            );
        }
    }

    /// The sends a recorded receive could read, in the checker's own order.
    ///
    /// The receive is installed into `self` first, because the rf enumeration
    /// is defined over a receive that is in the graph; callers therefore pass
    /// a scratch `Must` holding a *copy* of the graph, so the live graph is
    /// untouched.
    ///
    /// For a **non-monitor** receive the result is exactly what an ordinary
    /// execution would consider — the search does not get its own notion of
    /// which sends are available. It is *not* faithful for a monitor receive:
    /// the scratch `Must` has no monitors registered, so `is_monitor` is false
    /// there and the `porf_override` an ordinary execution would pass is lost.
    /// Monitors are outside conformance scope and probing a program that
    /// registers one is rejected, so that case is unreachable; the limitation
    /// is stated rather than relied upon.
    pub(crate) fn probe_recv_sources(&mut self, label: LabelEnum) -> Vec<Event> {
        let pos = self.probe_install(label);
        let mut rfs = self.checker.rfs(
            &self.current.graph,
            self.current.graph.recv_label(pos).unwrap(),
            self.is_monitor(&pos),
        );
        self.filter_symmetric_rfs(&mut rfs, pos);
        rfs
    }

    /// Point an installed receive at one of its sources.
    pub(crate) fn probe_set_rf(&mut self, pos: Event, rf: Option<Event>) {
        self.current.graph.change_rf(pos, rf);
    }

    /// Fix the value of an installed nondeterministic choice point.
    ///
    /// The second of the two decision operations `conf-plan.md` §5.2 names —
    /// the counterpart of [`Self::probe_set_rf`] for a receive. S1 originally
    /// shipped only the receive half, which left the search unable to install
    /// a chosen value and so unable to branch on one at all (backlog F35);
    /// the owner directed S1 be extended rather than have the search take
    /// whatever value the probe happened to produce.
    ///
    /// This is the `forward_revisit`-style mutation **without the cut**: the
    /// event is at the frontier, so nothing above it exists to delete, and a
    /// choice point carries no rf edge, so no clock depends on its value.
    /// Setting the result is therefore the whole operation — which is why it
    /// needs no `change_rf`-style repair pass.
    pub(crate) fn probe_set_value(&mut self, pos: Event, value: NondetValue) {
        match (self.current.graph.label_mut(pos), value) {
            (LabelEnum::CToss(ctlab), NondetValue::Toss(v)) => ctlab.set_result(v),
            (LabelEnum::Choice(chlab), NondetValue::Choice(v)) => {
                // Checked here rather than left to `set_result`'s bare
                // `assert!`, which names neither the value, the range, the
                // position, nor this function — developer finding O-1. A
                // value outside the range is one the program could never have
                // produced, so the message should say so.
                assert!(
                    chlab.range().contains(&v),
                    "probe: cannot set choice {v} at {pos}; the label's range \
                     is {:?} and a value outside it is one the program could \
                     never have produced",
                    chlab.range()
                );
                chlab.set_result(v)
            }
            // Two different mistakes, and the message has to tell them apart
            // — developer finding O-2, where a `Choice` given a `Toss` was
            // told "this is for CToss and Choice labels only".
            (LabelEnum::CToss(_), v) | (LabelEnum::Choice(_), v) => panic!(
                "probe: {v:?} is the wrong kind of value for the choice point \
                 at {pos}; a CToss takes NondetValue::Toss and a Choice takes \
                 NondetValue::Choice"
            ),
            (other, v) => panic!(
                "probe: cannot set {v:?} on the {other} at {pos}; \
                 probe_set_value is for CToss and Choice labels only"
            ),
        }
    }

    /// Install a label the probe recorded but did not add.
    ///
    /// This is the frontier operation the conformance search uses to extend a
    /// specification graph by one chosen event. It adds the label through the
    /// normal path, so stamps and views are computed exactly as an execution
    /// would compute them, and registers a send in the per-location caches so
    /// later receives can read it.
    ///
    /// What it deliberately does **not** do, and why that is safe here:
    ///
    /// - **no backward revisits** (`calc_revisits`): the inner search explores
    ///   by trying offers, never by revisiting, so the revisit queue would
    ///   never be read;
    /// - **no receive bookkeeping** (`register_recv`) and no rf choice: a
    ///   receive is installed by `probe_set_rf`'s caller, which decides what
    ///   it reads;
    /// - **no monitor delivery**: monitors are outside conformance scope.
    ///
    /// The label must sit at its thread's frontier — the search extends a
    /// graph, it does not patch holes in one — which is asserted rather than
    /// assumed, because a stale offer installed against a graph that has since
    /// grown would otherwise corrupt the row silently.
    pub(crate) fn probe_install(&mut self, label: LabelEnum) -> Event {
        let at = label.pos();
        assert_eq!(
            at.index as usize,
            self.current.graph.thread_size(at.thread),
            "probe: offer for {at} is not at its thread's frontier ({} events); \
             it was recorded against an older graph",
            self.current.graph.thread_size(at.thread)
        );
        let is_send = matches!(label, LabelEnum::SendMsg(_));
        let pos = self.add_to_graph(label);
        if is_send {
            self.current.graph.register_send(&pos);
        }
        pos
    }

    pub(crate) fn probe_active(&self) -> bool {
        self.probe.is_some()
    }

    /// Record a choice point and park its thread. Only called from a handler's
    /// handle-mode path, before anything has been added to the graph.
    fn probe_record(&mut self, offer: Offer) {
        info!("| Probe: offer {} at {}", offer.kind(), offer.pos());
        self.probe
            .as_mut()
            .expect("probe_record outside probe mode")
            .record(offer);
    }

    /// True iff a handler has just parked its thread, in which case the value
    /// it returned is a placeholder that must not reach user code.
    pub(crate) fn probe_take_just_parked(&mut self) -> bool {
        self.probe
            .as_mut()
            .and_then(ProbeCtx::take_just_parked)
            .is_some()
    }

    /// True iff a recorded park has not yet been consumed by the API layer.
    /// True iff a park is still waiting to be consumed by the API layer.
    ///
    /// `expect` rather than `is_some_and` for the same reason as
    /// `probe_take_offers`: with `is_some_and`, probe mode being off answers
    /// `false`, which makes `prober::probe_from`'s end-of-probe assertion —
    /// the tripwire for an API path that reached a handler without parking —
    /// pass vacuously. A tripwire that cannot fire is worse than none, because
    /// it is believed.
    pub(crate) fn probe_park_pending(&self) -> bool {
        self.probe
            .as_ref()
            .map(ProbeCtx::park_pending)
            .expect("probe_park_pending outside probe mode")
    }

    /// Take the offers this probe recorded.
    ///
    /// `expect`, not `unwrap_or_default`, and the difference is the seventh
    /// instance of a shape this work has hit six times already: a failure
    /// quietly turned into an answer. An empty `Vec` here reads downstream as
    /// "the specification can take no further step" — `prober` pairs it into a
    /// `Probed`, and the search turns that into `Cover::NoCover`, which is a
    /// **report**. So probe mode being off would surface as a conformance
    /// violation rather than as an error. Its twin `probe_record`, twenty
    /// lines above, already `expect`s the identical condition; the two simply
    /// disagreed. Found by review round 7.
    pub(crate) fn probe_take_offers(&mut self) -> Vec<Offer> {
        self.probe
            .as_mut()
            .map(ProbeCtx::take_offers)
            .expect("probe_take_offers outside probe mode")
    }

    /// Resets the Must instance for a new sample exploration.
    /// This avoids reallocating the entire Must struct between samples,
    /// reducing heap fragmentation and memory overhead.
    pub(crate) fn reset_for_sample(&mut self, seed: u64) {
        self.states.clear();
        self.current = MustState::new();
        self.monitors.clear();
        self.published_values.clear();
        self.stop = false;
        self.threshold = None;
        self.warn_limit = 1;
        self.config.seed = seed;
        self.rng = Pcg64Mcg::seed_from_u64(seed);
        self.replay_info = REPLAY::ReplayInformation::new(self.config.clone(), false);
        self.telemetry = Telemetry::default();
        let _ = self.telemetry.register_counter(&EXECS.to_owned());
        let _ = self.telemetry.register_counter(&BLOCKED.to_owned());
        let _ = self.telemetry.register_histogram(&EXECS_EST.to_owned());
        self.frozen_thread_index_map = None;
        self.thread_index_map.clear();
        self.next_thread_index.clear();
        self.choice_occurrence_counters.clear();
        #[cfg(feature = "symbolic")]
        self.symbolic_solver.reset();
        self.global_named_choices.clear();
    }

    pub(crate) fn gen_bool(&mut self) -> bool {
        self.rng.random_range(0..=1) == 0
    }

    pub(crate) fn current() -> Option<Rc<RefCell<Must>>> {
        CURRENT_MUST.with(|current_must| current_must.borrow().clone())
    }

    pub(crate) fn set_current(must: Option<Rc<RefCell<Self>>>) {
        CURRENT_MUST.with(|current_must| {
            *current_must.borrow_mut() = must;
        });
    }

    pub(crate) fn begin_execution(must: &Rc<RefCell<Must>>) {
        // `P4-MIXED` M6: the one entry every execution path takes (`explore`,
        // `explore_with_pool`, the pool workers, `parallel_verify`, the
        // prober, `testing::run_once`), counted for the no-replay test.
        #[cfg(test)]
        EXECUTIONS_BEGUN.with(|c| c.set(c.get() + 1));
        let mut must = must.borrow_mut();
        must.current.graph.initialize_for_execution();
        // The path solver starts with the literals of every constraint
        // evaluation already in the graph (the events this execution will
        // replay), not only those replayed so far: a fresh constraint is then
        // decided against all of the graph's literals, as ConDpor's consistency
        // `Model.sym` requires (`S.sat G.F`, `Condpor/Model.lean`). Rebuilding
        // the solver only as kept constraints replay let a fresh constraint on
        // another thread be decided before a kept, contradicting one replayed.
        // Replay still re-asserts each kept literal; a repeated literal does
        // not change satisfiability.
        #[cfg(feature = "symbolic")]
        {
            must.symbolic_solver.reset();
            let literals: Vec<(crate::symbolic::SymExpr, bool)> = must
                .current
                .graph
                .threads
                .iter()
                .flat_map(|t| t.labels.iter())
                .filter_map(|lab| match lab {
                    LabelEnum::ConstraintEval(c) => Some((c.expr().clone(), c.branch_taken())),
                    _ => None,
                })
                .collect();
            for (expr, taken) in literals {
                if taken {
                    must.symbolic_solver.assert(&expr);
                } else {
                    must.symbolic_solver.assert_not(&expr);
                }
            }
        }
        must.telemetry.coverage.new_eid();

        // A prune latches for the rest of its execution — that is what keeps
        // the completion gate off a pruned graph. Clearing it here is what
        // keeps one pruned execution from silencing every gate in the next.
        if let Some(conf) = must.conf.as_mut() {
            conf.begin_execution();
        }

        // Reset per-execution state for named choices
        // Initialize frozen mapping if not yet created (first execution)
        if must.frozen_thread_index_map.is_none() {
            must.frozen_thread_index_map = Some(HashMap::new());
            debug!("Initialized empty frozen thread index mapping for incremental freezing");
        }

        // Restore from frozen mapping (which grows incrementally as threads are discovered)
        let frozen_map = must.frozen_thread_index_map.as_ref().unwrap().clone();
        must.thread_index_map = frozen_map.clone();
        // Restore next_thread_index for each choice name
        must.next_thread_index = frozen_map
            .iter()
            .map(|(name, map)| (name.clone(), map.len()))
            .collect();

        if !frozen_map.is_empty() {
            let total_mappings: usize = frozen_map.values().map(|m| m.len()).sum();
            debug!("Restored frozen thread index mapping for {} choice names with {} total thread mappings",
                frozen_map.len(), total_mappings);
        }

        must.choice_occurrence_counters.clear();
        must.global_named_choices.clear();

        // TODO: when must is borrowed, the panic handler cannot capture
        // a counterexample. run_metrics_before() invokes must model code
        // that might panic, and it would be nice to refactor the code so that
        // a lock on Must is not held when calling run_metrics_before.
        must.run_metrics_before();
    }

    pub(crate) fn publish<T: Message + 'static>(&mut self, thread_id: ThreadId, val: T) {
        self.published_values
            .insert((thread_id, TypeId::of::<T>()), Val::new(val));
    }

    pub(crate) fn invoke_on_stop(monitor: &mut dyn Monitor) -> MonitorResult {
        let published_values =
            ExecutionState::with(|s| s.must.borrow_mut().published_values.clone());
        let execution_end = ExecutionEnd {
            condition: EndCondition::MonitorTerminated,
            published_values,
            _unused_lifetime: std::marker::PhantomData,
        };
        monitor.on_stop(&execution_end)
    }

    pub(crate) fn run_metrics_before(&mut self) {
        let eid = self.telemetry.coverage.current_eid();
        for cb in &mut self
            .config
            .callbacks
            .lock()
            .expect("Could not lock callbacks")
            .iter_mut()
        {
            cb.before(eid);
        }
    }

    pub(crate) fn run_metrics_at_end(&mut self) {
        for cb in &mut self
            .config
            .callbacks
            .lock()
            .expect("Could not lock callbacks")
            .iter_mut()
        {
            cb.at_end_of_exploration();
        }
    }

    pub(crate) fn to_thread_id(&self, task_id: TaskId) -> ThreadId {
        self.current.graph.to_thread_id(task_id)
    }

    pub(crate) fn to_task_id(&self, tid: ThreadId) -> Option<TaskId> {
        self.current.graph.to_task_id(tid)
    }

    pub(crate) fn set_parallel_queues(&mut self, pq: ExecutionGraphEnqueuePair) {
        self.pqueue = Some(pq);
    }

    pub(crate) fn reset_execution_graph(&mut self, eg: ExecutionGraph) {
        self.current.rqueue.clear();
        self.states.clear();
        self.current.graph = eg;
        #[cfg(feature = "symbolic")]
        self.symbolic_solver.reset();
    }

    /// Cheaply reset a Must instance for reuse by a new parallel task.
    /// Clears accumulated state (counters, states, monitors, telemetry)
    /// so stats start fresh for this task.
    pub(crate) fn reset_for_reuse(&mut self) {
        self.states.clear();
        self.current = MustState::new();
        self.monitors.clear();
        self.stop = false;
        self.threshold = None;
        self.published_values.clear();
        self.started_at = Instant::now();
        self.choice_occurrence_counters.clear();
        self.global_named_choices.clear();
        self.max_graph_events = 0;
        // Reset telemetry so stats() starts from zero for this task.
        self.telemetry = Telemetry::new(self.config.keep_per_execution_coverage);
        let _ = self.telemetry.register_counter(&EXECS.to_owned());
        let _ = self.telemetry.register_counter(&BLOCKED.to_owned());
        let _ = self.telemetry.register_histogram(&EXECS_EST.to_owned());
        // Note: frozen_thread_index_map, thread_index_map, next_thread_index,
        // config, rng are intentionally NOT reset — they are either set
        // explicitly by the caller (frozen map) or persist across tasks.
    }

    /// The parallel driver's hand-out of the current state: when its queue holds revisits at two or more stamps,
    /// those below the median stamp leave with a copy of the current graph; the higher ones stay. A revisit keyed at
    /// stamp k reads only events of stamp at most k (a forward revisit cuts to its event's stamp; a backward one is
    /// keyed by its send's stamp and keeps that send's porf), and the queue is popped highest stamp first. So the
    /// events a handed-out revisit reads are those the current state would still hold when it reached that revisit.
    /// Each revisit is explored once, here or by the taker. The taker's state starts with a fresh `conf_carry`, as
    /// every handed-out saved state does.
    pub(crate) fn split_current_rqueue(&mut self) -> Option<(ExecutionGraph, RQueue)> {
        let keys = self.current.rqueue.len();
        if keys < 2 {
            return None;
        }
        let mid = *self
            .current
            .rqueue
            .keys()
            .nth(keys / 2)
            .expect("at least two keys");
        let high = self.current.rqueue.split_off(&mid);
        let low = std::mem::replace(&mut self.current.rqueue, high);
        Some((self.current.graph.clone(), low))
    }

    /// Drain only the saved states (not current). Returns them as work items.
    /// Current state remains in place, untouched.
    pub(crate) fn drain_saved_states(&mut self) -> Vec<(ExecutionGraph, RQueue)> {
        self.states
            .drain(..)
            .map(|state| (state.graph, state.rqueue))
            .collect()
    }

    /// The current state's revisit queue (the parallel driver's task log reads it).
    pub(crate) fn current_rqueue(&self) -> &RQueue {
        &self.current.rqueue
    }

    /// Check if the current state's revisit queue is empty.
    pub(crate) fn current_rqueue_empty(&self) -> bool {
        self.current.rqueue.is_empty()
    }

    /// Load a state stack with partitioned queues (for parallel workers).
    /// Each state gets its graph and a partitioned subset of its revisits.
    pub(crate) fn load_state_stack(&mut self, mut stack: Vec<(ExecutionGraph, RQueue)>) {
        self.states.clear();

        if stack.is_empty() {
            return;
        }

        // Pop the last entry — it becomes current
        let (last_graph, last_rqueue) = stack.pop().unwrap();
        self.current.graph = last_graph;
        self.current.rqueue = last_rqueue;

        // Remaining entries become saved states (moved, not cloned)
        for (graph, rqueue) in stack {
            self.states.push(MustState {
                graph,
                rqueue,
                ..Default::default()
            });
        }
    }

    /// Add the replay information to a fresh instance of Must
    pub(crate) fn load_replay_information(&mut self, replay_info: REPLAY::ReplayInformation) {
        self.replay_info = replay_info;
        self.current = self.replay_info.extract_error_state();
        self.config = self.replay_info.config();
    }

    /// Extract the replay information from a failing execution
    pub(crate) fn store_replay_information(&mut self, pos: Option<Event>) {
        // Neither a probe nor a conformance run is an execution anyone can
        // replay: both deliberately stop threads at positions whose labels were
        // never installed, so sorting the graph "up to" the failing position
        // indexes past the end of a thread's row. The resulting index panic
        // then *replaces* the original one, which silently destroys the
        // diagnostics these modes exist to raise -- the out-of-scope
        // rejection, the unconsumed-park tripwire, and §8's guards. Failures
        // are reported to the caller instead (conf-plan.md §5.1, §4.2), so
        // there is nothing to persist here.
        //
        // **The conformance half was missing and cost six of the eight
        // outer-run scope guards their message** (developer's gate-3 report,
        // F-C): S4 widened `probe_reject` to `reject_out_of_scope` so the
        // guards fire on the outer run, and did not widen this exemption
        // three lines below it. The guard fired; the caller saw "index out of
        // bounds".
        if self.probe_active() || self.conf.is_some() {
            return;
        }

        println!("Random schedule seed: {:?}.", self.config().seed);

        if !self.replay_info.error_found() {
            let sorted_error_graph = self.current.graph.top_sort(pos);

            let replay_info = REPLAY::ReplayInformation::create(
                sorted_error_graph,
                self.current.clone(),
                self.config.clone(),
            );

            let error_trace_file = self.config.error_trace_file.as_ref();
            match error_trace_file {
                None => {
                    warn!("No counterexample trace will because Must is not configured with a filename. Use `Config::with_error_trace()`");
                }
                Some(f) => {
                    let mut file = File::create(f).unwrap();
                    match serde_json::to_string_pretty(&replay_info) {
                        Ok(replay_str) => {
                            writeln!(&mut file, "{}", replay_str).unwrap();
                        }
                        Err(err) => {
                            println!("Can't serialize graph to json: {}", err);
                        }
                    };
                    self.replay_info = replay_info;
                }
            }
        }
    }

    /// If the replayed event, i.e., `label` matches the `current_event`, it means
    /// that the `current_event` from the linearization has been replayed.
    /// So, now it's time to replay the next event from the linearization.
    fn try_consume(&mut self, label: &LabelEnum) {
        if self.replay_info.replay_mode() {
            if let Some(current_event) = self.replay_info.current_event() {
                if label.pos() == current_event.pos() {
                    // Playing the current event.
                    info!("|| Consuming {}", label);
                    self.replay_info.reset_current_event();
                } else {
                    std::io::stderr().flush().unwrap();
                    panic!(
                        "Replay failure: Executing {} instead of the counterexample's {}",
                        label.pos(),
                        current_event.pos()
                    );
                }
            }
        }
    }

    /// This function tries to consume the current event (if possible)
    /// and updates the graph with any field that was lost during (de)serialization.
    fn process_event(&mut self, label: LabelEnum) {
        self.current.graph.unreplayed_events.remove(&label.pos());
        self.try_consume(&label);
        self.recover_lost_data(label);
    }

    pub(crate) fn handle_register_mon(&mut self, monitor_info: MonitorInfo) {
        self.reject_out_of_scope("monitor registration");
        self.monitors.insert(monitor_info.thread_id, monitor_info);
    }

    /// Returns the value read, if any, along with the rlab's receiving channel index, if any.
    /// Note: It can be that there is a "value" but no index (Val::default, during replay).
    pub(crate) fn handle_recv(
        &mut self,
        rlab: RecvMsg,
        blocking: bool,
    ) -> (Option<Val>, Option<usize>) {
        // See `handle_send`: the channel's own model is invisible to any
        // config check, and the guard sits at entry rather than inside the
        // probe branch.
        if rlab.comm() == CommunicationModel::TotalOrder {
            self.reject_out_of_scope("a TotalOrder (mailbox) receive");
        }
        if self.is_replay(rlab.pos()) {
            info!("| Replay Mode for receive {}", rlab);
            // Try to see if the `current_event` matches `rlab`
            let pos = rlab.pos();
            let lab = LabelEnum::RecvMsg(rlab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);

            // If the send that R reads from has a different reader R', assert that
            // R' is in a cancelled async receive, then fix up the reader.
            let g = &mut self.current.graph;
            // `process_event` above put a `RecvMsg` at `pos`. It could only be
            // something else — a `Block` — if a blocked thread had been
            // rescheduled past its blocked index, which the `Block` arm of
            // `is_thread_runnable` exists to prevent.
            let rlab = g.recv_label(pos).expect(
                "replay installed a receive here; a Block would mean a blocked thread ran on",
            );
            if let Some(send_pos) = rlab.rf() {
                let slab = g.send_label(send_pos).unwrap();
                if let Some(reader) = slab.reader() {
                    if reader != pos {
                        // Verify R' is in a cancelled async receive (same check as cons.rs),
                        // OR that the mismatch is due to monitor message tracking.
                        // not a PollerMsg/WakeMsg, and a later event on R's thread reads
                        // from a PollerMsg::Cancel.
                        assert!(
                            slab.is_monitored_from(&pos.thread)
                            || slab.is_monitored_from(&reader.thread)
                            || (slab.val.as_any_ref().downcast_ref::<PollerMsg>().is_none()
                            && slab.val.as_any_ref().downcast_ref::<WakeMsg>().is_none()
                            && g.get_thr(&reader.thread).labels[(reader.index as usize + 1)..]
                                .iter()
                                .any(|lab| {
                                    if let LabelEnum::RecvMsg(recv) = lab {
                                        recv.rf().is_some_and(|rf| {
                                            if let LabelEnum::SendMsg(send) = g.label(rf) {
                                                send.val.as_any_ref().downcast_ref::<PollerMsg>()
                                                    .is_some_and(|msg| matches!(msg, PollerMsg::Cancel))
                                            } else {
                                                false
                                            }
                                        })
                                    } else {
                                        false
                                    }
                                })),
                            "Replay: send {} has reader {} but replaying receive {} and reader is not in a cancelled async receive",
                            send_pos, reader, pos
                        );
                        let slab = g.send_label_mut(send_pos).unwrap();
                        if slab.is_monitored_from(&pos.thread) {
                            // Monitor is replaying its receive; add as monitor reader
                            slab.add_monitor_reader(pos);
                        } else if slab.is_monitored_from(&reader.thread) {
                            // Existing reader is a monitor; move it to monitor readers
                            slab.add_monitor_reader(reader);
                            slab.set_reader(Some(pos));
                        } else {
                            slab.push_cancelled_recv_reader(reader);
                            slab.set_reader(Some(pos));
                        }
                    }
                }
            }

            let g = &self.current.graph;
            // Fetch it again, it might have been updated
            let rlab = g.recv_label(pos).unwrap();
            return (g.val_copy(pos), g.get_receiving_index(rlab));
        }
        info!("| Handle Mode for {}", rlab);

        // `P4-MIXED` M4, site (i); see `handle_send`.
        if let Some(conf) = self.conf.as_ref() {
            if let Err(e) = crate::conformance::obs::check_annotation_at(
                &self.current.graph,
                rlab.pos(),
                rlab.annotation(),
                conf.visible(),
                conf.mode().engine_label(),
            ) {
                panic!("conformance: {e}");
            }
        }

        if self.probe_active() {
            // Probe: a receive is only a choice point if it is *enabled*. The
            // design (conf-plan.md §5.1) requires deciding that before
            // parking, because a blocking receive with nothing to read is not
            // a choice the specification can make — its thread is not enabled,
            // and the graph must record that with a `Block` so the status of
            // that thread is right.
            //
            // Deciding it needs the rf enumeration, which is defined over an
            // installed receive. So install, enumerate, and un-install again
            // if we are going to park: `remove_last` puts the graph back
            // exactly as it was, the label having had no other effect.
            let pos = self.add_to_graph(LabelEnum::RecvMsg(rlab.clone()));
            let mut sources = self.checker.rfs(
                &self.current.graph,
                self.current.graph.recv_label(pos).unwrap(),
                self.is_monitor(&pos),
            );
            self.filter_symmetric_rfs(&mut sources, pos);

            if !sources.is_empty() || !blocking {
                self.current.graph.remove_last(pos.thread);
                // The question is asked, the label is gone: give its stamp
                // back too, so asking leaves no trace at all.
                self.current.graph.release_last_stamp();
                // A non-blocking receive may also read nothing.
                self.probe_record(Offer::recv(LabelEnum::RecvMsg(rlab), sources, !blocking));
                return (None, None);
            }

            // Blocking with nothing to read: not enabled. Fall through to the
            // ordinary path, which replaces the receive with a `Block`, and do
            // not offer it. `visit_rfs` enumerates again rather than taking
            // the `sources` computed above; that is deliberate — the graph has
            // not changed between the two calls, so the answers necessarily
            // agree, and threading a precomputed list into `visit_rfs` would
            // add a probe-only parameter to a function every execution uses.
            let val = self.visit_rfs(pos, blocking);
            self.current.graph.register_recv(&pos);
            let g = &self.current.graph;
            return (
                val,
                g.recv_label(pos).and_then(|r| g.get_receiving_index(r)),
            );
        }

        let pos = self.add_to_graph(LabelEnum::RecvMsg(rlab));
        let val = self.visit_rfs(pos, blocking);
        self.current.graph.register_recv(&pos);
        let g = &self.current.graph;
        (
            val,
            g.recv_label(pos).and_then(|r| g.get_receiving_index(r)),
        )
    }

    pub(crate) fn handle_inbox(
        &mut self,
        ilab: Inbox,
    ) -> (Vec<Option<Val>>, Vec<Option<usize>>, bool) {
        self.reject_out_of_scope("inbox");
        if self.is_replay(ilab.pos()) {
            info!("| Replay Mode for receive {}", ilab);
            let mut ilab = ilab;

            if let Some(saved) = self.current.graph.inbox_label(ilab.pos()) {
                ilab.set_rf(saved.rfs());
            }

            let pos = ilab.pos();
            let lab = LabelEnum::Inbox(ilab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);

            let g = &self.current.graph;
            let ilab = g.inbox_label(pos).unwrap();
            let vals = self.inbox_vals_copy(pos);
            return (vals, g.get_receiving_indexes(ilab), false);
        }

        info!("| Handle Mode for {}", ilab);

        let pos = self.add_to_graph(LabelEnum::Inbox(ilab));
        let vals = self.visit_inbox_rfs(pos);
        self.current.graph.register_inbox(&pos);
        let g = &self.current.graph;
        let blocked = matches!(g.label(pos), LabelEnum::Block(_));
        let indexes = match g.inbox_label(pos) {
            Some(il) => g.get_receiving_indexes(il),
            None => Vec::new(),
        };
        (vals, indexes, blocked)
    }

    // Returns the events that *might* be stuck waiting for the send,
    // in case this is a replay.
    pub(crate) fn handle_send(&mut self, slab: SendMsg) -> Vec<Event> {
        // A channel carries its own communication model, which no config check
        // can see -- exactly why conf-plan.md §9 asks for a handler-entry
        // guard as well as the constructor assertion. Checked before the
        // replay branch so every guard sits at entry and the placement needs
        // no invariant to justify it.
        if slab.comm() == CommunicationModel::TotalOrder {
            self.reject_out_of_scope("a TotalOrder (mailbox) send");
        }
        let spos = slab.pos();
        let mut stuck: Vec<Event> = Vec::new();
        if self.is_replay(spos) {
            info!("| Replay Mode for {} with reader {:?}", slab, slab.reader());
            let lab = LabelEnum::SendMsg(slab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);

            // Wake up the tasks that (want to) read from this send
            let LabelEnum::SendMsg(slab) = self.current.graph.label(spos) else {
                unreachable!()
            };
            // The reader might be stuck waiting us, inform caller
            // to handle appropriately (has access to ExecutionState).
            if let Some(r) = slab.reader() {
                stuck.push(r)
            }
            // Similar for monitor readers
            slab.monitor_readers().iter().for_each(|&r| stuck.push(r));
            return stuck;
        }
        info!("| Handle Mode for {}", slab);

        // `P4-MIXED` M4, site (i): the well-formedness check at append, under
        // conformance only (a probe `Must` has `conf = None`; the inner search
        // checks its offers itself, site (ii) in `search.rs`).
        if let Some(conf) = self.conf.as_ref() {
            if let Err(e) = crate::conformance::obs::check_annotation_at(
                &self.current.graph,
                slab.pos(),
                slab.annotation(),
                conf.visible(),
                conf.mode().engine_label(),
            ) {
                panic!("conformance: {e}");
            }
        }

        if self.probe_active() {
            // Probe: record what this send would be and park the thread. The
            // returned vector is a placeholder; the API layer suspends the
            // thread before it can be observed.
            self.probe_record(Offer::new(LabelEnum::SendMsg(slab)));
            return stuck;
        }

        trace!("[must.rs] Handling send at position {}", slab.pos());

        let pos = self.add_to_graph(LabelEnum::SendMsg(slab));
        trace!("[must.rs] Adding the system send {}", pos);

        // Consider dropping the send message
        // TODO: Estimation mode

        // TODO: Currently, we consider dropping the message at the time the send appears.
        // If there's no one to receive, we might be doing unnecessary work.
        // For models apart from Mailbox/TotalOrder, we could instead lazily
        // consider message drops implicitly at the time a receive is added:
        // receiving from a later send is equivalent to dropping the send.
        // For models apart from mailbox (?), checking consistency remains
        // polynomial but might require some caching to do it efficiently
        // (which sends have implicitly been dropped).
        let slab = self.current.graph.send_label(pos).unwrap();
        if slab.is_lossy() && self.dropped_messages() < self.config.lossy_budget {
            push_worklist(
                &mut self.current.rqueue,
                slab.stamp(),
                RevisitEnum::new_forward(pos, Event::new_init()),
            )
        }

        self.calc_revisits(pos);
        self.current.graph.register_send(&spos);

        // §4.1's fresh-add gate for a send. It follows **both** `calc_revisits`
        // and `register_send`: the first so this send's backward revisits are
        // already queued when a prune happens (§4.1's "sibling semantics
        // preserved for free" — the siblings survive the prune), the second so
        // the graph the gate sees is the graph `Step` sees, with the send in
        // `ExecutionGraph::sends`.
        //
        // The replay branch returned far above, so a replayed send never
        // reaches here — one logical event, one gate call.
        self.conf_gate_at(crate::conformance::ctx::Gate::FreshSend, Some(pos));

        // stuck is only used during replay
        assert!(stuck.is_empty());
        stuck
    }

    /// Returns the next thread id to use in thread creation.
    pub(crate) fn next_thread_id(&self, pos: &Event) -> ThreadId {
        let parent_tclab: TCreate = self.current.graph.get_thread_tclab(pos.thread);
        let mut origination_vec = parent_tclab.origination_vec();
        origination_vec.push(pos.index);
        self.current.graph.tid_for_spawn(pos, &origination_vec)
    }

    /// Returns the origination_vec for the given thread.
    pub(crate) fn thread_origination_vec(&self, tid: ThreadId) -> Vec<u32> {
        self.current.graph.get_thread_tclab(tid).origination_vec()
    }

    /// Returns the filtered_origination_vec for the given thread.
    pub(crate) fn thread_filtered_origination_vec_from_tid(&self, tid: ThreadId) -> Vec<u32> {
        self.current
            .graph
            .get_thread_tclab(tid)
            .filtered_origination_vec()
    }

    /// Counts the number of TCreate events in the given thread up to and including
    /// the specified event index, excluding those whose names contain the filter pattern.
    fn count_filtered_tcreate_events(
        &self,
        thread: ThreadId,
        up_to_index: u32,
        filter_pattern: &str,
    ) -> u32 {
        let mut count = 0;
        let thread_size = self.current.graph.thread_size(thread) as u32;

        // Iterate only up to the minimum of up_to_index and the actual thread size - 1
        // (since we're currently adding a new event at up_to_index, it may not exist yet)
        let max_idx = up_to_index.min(thread_size.saturating_sub(1));

        for idx in 0..=max_idx {
            let event = Event::new(thread, idx);
            if let LabelEnum::TCreate(tclab) = self.current.graph.label(event) {
                // Check if this thread creation should be counted
                let should_count = if let Some(ref name) = tclab.name() {
                    !name.contains(filter_pattern)
                } else {
                    // Unnamed threads are counted
                    true
                };

                if should_count {
                    count += 1;
                }
            }
        }

        count
    }

    pub(crate) fn handle_tcreate(
        &mut self,
        tid: ThreadId,
        cid: TaskId,
        sym_cid: Option<ThreadId>,
        pos: Event,
        name: Option<String>,
        is_daemon: bool,
    ) {
        // Symmetric spawning is outside conformance scope (conf-plan.md §1/§9),
        // and the reason is specific rather than precautionary. A symmetric
        // thread's `Begin` carries a `sym_id`, which is the only thing that
        // makes `filter_symmetric_rfs` narrow anything — and that filter runs
        // inside the receive preflight, so it would silently remove sources a
        // receive *could* consistently read (`cons.rs` has no symmetry
        // reasoning at all, so consistency is symmetry-blind and the filter is
        // a pure post-narrowing). The search loops the sources it is offered,
        // so a dropped source is a cover never found and a conformance
        // violation reported that does not exist. Guarding here makes the
        // filter provably inert on the probe path. Backlog A11.
        //
        // At handler entry, above the replay branch, like the other seven
        // scope guards — a probe replays, so a guard inside the probe branch
        // would be skipped for anything already in the prefix.
        if sym_cid.is_some() {
            self.reject_out_of_scope("symmetric thread spawning");
        }
        // §3 item 5's other rule: `"main"` is the reserved declared name for
        // each program's own main thread, so it may not also be a `Builder`
        // name. Without this the collision is still caught — `resolve` sees
        // two threads carrying the name and raises `AmbiguousName` — but only
        // at extraction, inside a gate, blamed on whichever program the
        // classifier picks. Here it is caught at the declaration that caused
        // it. Gated on the engine, so an ordinary `verify` is unaffected.
        // (Gate-4 review, M3: the ban was required by criterion 9 and existed
        // in neither the code nor the record.)
        if (self.conf.is_some() || self.probe.is_some()) && name.as_deref() == Some("main") {
            panic!(
                "conformance: `\"main\"` is reserved for each program's own main \
                 thread (conf-plan.md §8) and may not be used as a `Builder` \
                 thread name"
            );
        }
        let parent_tclab: TCreate = self.current.graph.get_thread_tclab(pos.thread);
        let mut origination_vec = parent_tclab.origination_vec();
        origination_vec.push(pos.index);

        // Compute filtered_origination_vec
        let mut filtered_origination_vec = parent_tclab.filtered_origination_vec();
        let filtered_count = self.count_filtered_tcreate_events(
            pos.thread,
            pos.index,
            crate::FILTERED_THREAD_NAME_PATTERN,
        );
        filtered_origination_vec.push(filtered_count);

        let tclab = TCreate::new(
            pos,
            tid,
            name,
            is_daemon,
            sym_cid,
            origination_vec,
            filtered_origination_vec,
        );

        if self.is_replay(pos) {
            info!("| Replay Mode for {}", tclab);
            // Try to see if the `current_event` matches `tclab`
            self.current.graph.set_task_for_replay(tid, cid);
            let lab = LabelEnum::TCreate(tclab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            return;
        }
        info!("| Handle Mode for {}", tclab);

        let spawn_pos = self.add_to_graph(LabelEnum::TCreate(tclab.clone()));
        assert_eq!(spawn_pos, pos);

        self.current.graph.add_new_thread(tclab, cid);
        let blab = Begin::new(Event::new(tid, 0), Some(spawn_pos), sym_cid);

        self.add_to_graph(LabelEnum::Begin(blab));
    }

    /// P5 amendment 1 (B9): under `--assertions-as-err`, whether `t` stopped at a summarised failed
    /// assertion (its last label is `Block(Assert)`; the thread is suspended there for good), and
    /// the assertion's message. A join of such a thread returns (`thread::JoinHandle::join` gives
    /// `Err`), as main's await of a stopped process does in JMC.
    fn stopped_at_assertion(&self, t: ThreadId) -> Option<Option<String>> {
        if !self.config.assertions_as_err {
            return None;
        }
        match self.current.graph.thread_last(t) {
            Some(LabelEnum::Block(b)) if matches!(b.btype(), BlockType::Assert) => {
                Some(b.msg().map(str::to_owned))
            }
            _ => None,
        }
    }

    pub(crate) fn handle_tjoin(&mut self, tjlab: TJoin) -> Option<Val> {
        if self.is_replay(tjlab.pos()) {
            info!("| Replay Mode for {}", tjlab);
            // Try to see if the `current_event` matches `tjlab`
            let lab = LabelEnum::TJoin(tjlab.clone());
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            if let Some(msg) = self.stopped_at_assertion(tjlab.cid()) {
                return Some(Val::new(crate::thread::AssertionStopped(msg)));
            }
            return Some(
                cast!(
                    self.current.graph.thread_last(tjlab.cid()).unwrap(),
                    LabelEnum::End
                )
                .result()
                .clone(),
            );
        }
        info!("| Handle Mode for {}", tjlab);

        if self.current.graph.is_thread_complete(tjlab.cid()) {
            let cid = tjlab.cid();
            self.add_to_graph(LabelEnum::TJoin(tjlab));
            Some(
                cast!(self.current.graph.thread_last(cid).unwrap(), LabelEnum::End)
                    .result()
                    .clone(),
            )
        } else if let Some(msg) = self.stopped_at_assertion(tjlab.cid()) {
            self.add_to_graph(LabelEnum::TJoin(tjlab));
            Some(Val::new(crate::thread::AssertionStopped(msg)))
        } else {
            self.add_to_graph(LabelEnum::Block(Block::new(
                tjlab.pos(),
                BlockType::Join(tjlab.cid()),
            )));
            None
        }
    }

    pub(crate) fn handle_tend(&mut self, elab: End) {
        if self.is_replay(elab.pos()) {
            info!("| Replay Mode for {}", elab);
            let lab = LabelEnum::End(elab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            return;
        }
        info!("| Handle Mode for {}", elab);
        self.add_to_graph(LabelEnum::End(elab));
    }

    pub(crate) fn handle_unique(&mut self, nclab: Unique) -> Loc {
        let chan = nclab.get_loc();
        if self.is_replay(nclab.pos()) {
            info!("| Replay Mode for {}", nclab);
            let lab = LabelEnum::Unique(nclab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            return chan;
        }
        info!("| Handle Mode for {}", nclab);
        self.add_to_graph(LabelEnum::Unique(nclab));
        chan
    }

    pub(crate) fn handle_ctoss(&mut self, ctlab: CToss) -> bool {
        if self.is_replay(ctlab.pos()) {
            info!("| Replay Mode for {}", ctlab);
            // Try to see if the `current_event` matches `ctlab`
            let lab = LabelEnum::CToss(ctlab.clone());
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            if let LabelEnum::CToss(tclab) = self.current.graph.label(ctlab.pos()) {
                return tclab.result();
            }
            std::io::stderr().flush().unwrap();
            panic!();
        }
        info!("| Handle Mode for {}", ctlab);

        if self.probe_active() {
            self.probe_record(Offer::new(LabelEnum::CToss(ctlab)));
            return false;
        }

        let maximal = ctlab.maximal();

        let pos = self.add_to_graph(LabelEnum::CToss(ctlab));
        let stamp = self.current.graph.label(pos).stamp();

        if self.config.mode == ExplorationMode::Estimation {
            return self.pick_ctoss(pos);
        }

        push_worklist(
            &mut self.current.rqueue,
            stamp,
            RevisitEnum::new_forward(pos, Event::new_init()),
        );
        maximal
    }

    /// Handle a CToss with a predetermined value. Similar to handle_ctoss but does not add revisits.
    pub(crate) fn handle_ctoss_predetermined(&mut self, mut ctlab: CToss, value: bool) -> bool {
        self.reject_out_of_scope("predetermined named choice");
        if self.is_replay(ctlab.pos()) {
            info!(
                "| Replay Mode for {} with predetermined value {}",
                ctlab, value
            );
            // In replay mode, validate the event exists and process it
            ctlab.set_result(value);
            ctlab.set_predetermined();
            let lab = LabelEnum::CToss(ctlab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            // Return the predetermined value (ignoring what was in the graph)
            return value;
        }

        info!(
            "| Handle Mode for {} with predetermined value {}",
            ctlab, value
        );

        ctlab.set_result(value);
        ctlab.set_predetermined();
        self.add_to_graph(LabelEnum::CToss(ctlab));
        // Note: We don't add a revisit here because the value is predetermined
        value
    }

    pub(crate) fn handle_choice(&mut self, chlab: Choice) -> usize {
        let result = chlab.result();
        let end = *chlab.range().end();

        if self.is_replay(chlab.pos()) {
            info!("| Replay Mode for {}", chlab);
            // Try to see if the `current_event` matches `chlab`
            let lab = LabelEnum::Choice(chlab.clone());
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            if let LabelEnum::Choice(tclab) = self.current.graph.label(chlab.pos()) {
                return tclab.result();
            }
            std::io::stderr().flush().unwrap();
            panic!();
        }
        info!("| Handle Mode for {}", chlab);

        if self.probe_active() {
            self.probe_record(Offer::new(LabelEnum::Choice(chlab)));
            return 0;
        }

        let pos = self.add_to_graph(LabelEnum::Choice(chlab));
        let stamp = self.current.graph.label(pos).stamp();

        if self.config.mode == ExplorationMode::Estimation {
            return self.pick_choice(pos);
        }
        if result < end {
            // a revisit is needed only if the range has further elements
            push_worklist(
                &mut self.current.rqueue,
                stamp,
                RevisitEnum::new_forward(pos, Event::new_init()),
            );
        }
        result
    }

    pub(crate) fn handle_block(&mut self, blab: Block) {
        if self.is_replay(blab.pos()) {
            info!("| Replay Mode for {}", blab);
            let lab = LabelEnum::Block(blab);
            self.current.graph.validate_replay_event(&lab);
            self.process_event(lab);
            return;
        }
        self.add_to_graph(LabelEnum::Block(blab));
    }

    pub(crate) fn handle_sample<
        T: Clone + std::fmt::Debug + Serialize + for<'a> Deserialize<'a>,
        D: Distribution<T>,
    >(
        &mut self,
        pos: Event,
        distr: D,
        max_samples: usize,
    ) -> T {
        self.reject_out_of_scope("sample");
        if self.is_replay(pos) {
            info!("| Replay mode for sample");
            let l = self.current.graph.label(pos);
            match l {
                LabelEnum::Sample(s) => {
                    let v = s.current().clone();
                    self.try_consume(&LabelEnum::Sample(s.clone())); // consume the next element in the trace being replayed
                    return serde_json::from_value(v).unwrap();
                }
                _ => panic!(),
            }
        }

        assert!(max_samples > 0);

        let mut it = self.rng.clone().sample_iter(distr);
        let first = it.next().unwrap();
        let rest = if max_samples == 1 {
            vec![]
        } else {
            it.take(max_samples - 2)
                .map(|val| serde_json::to_value(val).unwrap())
                .collect::<Vec<serde_json::Value>>()
        };
        let l = LabelEnum::Sample(Sample::new(
            pos,
            serde_json::to_value(first.clone()).unwrap(),
            rest,
        ));

        info!("| Handle Mode for {}", l);

        let pos = self.add_to_graph(l);

        if max_samples > 1 {
            let stamp = self.current.graph.label(pos).stamp();
            push_worklist(
                &mut self.current.rqueue,
                stamp,
                RevisitEnum::new_forward(pos, Event::new_init()),
            );
        }
        first
    }

    /// Symbolic variable creation is forced bookkeeping, not a choice point:
    /// it installs a label and offers nothing to decide, so a probe installs it
    /// like any other forced event. The *branch* on a symbolic constraint is
    /// the choice point, and `handle_constraint_eval` rejects it under probe
    /// because symbolic execution is outside conformance scope.
    #[cfg(feature = "symbolic")]
    pub(crate) fn handle_symbolic_var(&mut self, lab: SymbolicVar) {
        if self.is_replay(lab.pos()) {
            let actual = LabelEnum::SymbolicVar(lab);
            self.current.graph.validate_replay_event(&actual);
            self.process_event(actual);
            return;
        }

        self.add_to_graph(LabelEnum::SymbolicVar(lab));
    }

    #[cfg(feature = "symbolic")]
    pub(crate) fn handle_constraint_eval(&mut self, mut lab: ConstraintEval) -> bool {
        self.reject_out_of_scope("symbolic constraint evaluation");
        if self.is_replay(lab.pos()) {
            let pos = lab.pos();

            let stored = match self.current.graph.label(pos).clone() {
                LabelEnum::ConstraintEval(c) => c,
                other => panic!("expected constraint at {}, got {}", pos, other),
            };

            let lab = LabelEnum::ConstraintEval(lab.clone());
            self.current.graph.validate_replay_event(&lab);
            self.process_event(LabelEnum::ConstraintEval(stored.clone()));
            self.add_constraint_to_path_solver(&stored);
            return stored.branch_taken();
        }

        let true_sat = self.symbolic_solver.sat_with(lab.expr());
        let false_sat = self.symbolic_solver.sat_with_not(lab.expr());

        if !true_sat && !false_sat {
            panic!(
                "both a constraint and its negation are unsatisfiable for {:?}",
                lab.expr()
            );
        }

        let chosen = true_sat;
        lab.set_branch_taken(chosen);

        let pos = self.add_to_graph(LabelEnum::ConstraintEval(lab.clone()));
        self.add_constraint_to_path_solver(&lab);

        if true_sat && false_sat {
            push_worklist(
                &mut self.current.rqueue,
                self.current.graph.label(pos).stamp(),
                RevisitEnum::new_forward(pos, Event::new_init()),
            );
        }

        chosen
    }

    #[cfg(feature = "symbolic")]
    fn add_constraint_to_path_solver(&mut self, c: &ConstraintEval) {
        if c.branch_taken() {
            self.symbolic_solver.assert(c.expr());
        } else {
            self.symbolic_solver.assert_not(c.expr());
        }
    }

    // Unused since `is_maximal_constraint` reads `prevF` directly; kept with
    // the never-called backward check below.
    #[cfg(feature = "symbolic")]
    #[allow(dead_code)]
    fn symbolic_solver_for_graph(&self, g: &ExecutionGraph) -> SymbolicSolver {
        let mut solver = SymbolicSolver::new();

        let mut labels = g
            .threads
            .iter()
            .flat_map(|t| t.labels.iter())
            .collect::<Vec<_>>();

        labels.sort_by_key(|lab| lab.stamp());

        for lab in labels {
            if let LabelEnum::ConstraintEval(c) = lab {
                if c.branch_taken() {
                    solver.assert(c.expr());
                } else {
                    solver.assert_not(c.expr());
                }
            }
        }

        solver
    }

    // TODO: This code is never run. Change it in the future.
    #[cfg(feature = "symbolic")]
    #[allow(dead_code)]
    fn symbolic_backward_revisit_is_sat(&self, rev: &Revisit) -> bool {
        if !self.config.symbolic {
            return true;
        }

        let view = self.current.graph.revisit_view(rev);
        let mut g = self.current.graph.copy_to_view(&view);
        g.change_rf_placement(rev.pos, &rev.rev);

        self.symbolic_solver_for_graph(&g).is_sat()
    }

    /// Maximal addition of a constraint evaluation `c` deleted by the revisit
    /// `rev`: ConDpor's `MaxCons` (`Condpor/Alg.lean`) with the tie-break
    /// `TieBreak.se` (`Condpor/Solver.lean`). The maximal outcome is
    /// `pref F φ = sat(F ∪ {φ})`, and `F` is `prevF c w`: the literals of the
    /// events of `Previous_G(c, w)` other than `c`, i.e. of every event of the
    /// current graph added before `c` (deleted by `rev` or not) and of every
    /// event `porf`-before the revisiting send(s).
    ///
    /// The literals of the revisit's kept graph alone (the earlier rule) miss
    /// those of deleted events added before `c`, which can force `c`'s outcome:
    /// the revisit was then refused and its executions lost.
    #[cfg(feature = "symbolic")]
    fn is_maximal_constraint(&self, c: &ConstraintEval, rev: &Revisit) -> bool {
        let g = &self.current.graph;

        // `w`'s `porf` prefix (`Previous`'s second clause).
        let mut prefix = VectorClock::new();
        match &rev.rev {
            RevisitPlacement::Default(s) => prefix.update(g.send_label(*s).unwrap().porf()),
            RevisitPlacement::Inbox(sends) => {
                for &s in sends {
                    prefix.update(g.send_label(s).unwrap().porf());
                }
            }
        }

        // `prevF c w`: added before `c` (`Previous`'s first clause, `c` itself
        // excluded), or `porf`-before `w`.
        let mut solver = SymbolicSolver::new();
        for lab in g.threads.iter().flat_map(|t| t.labels.iter()) {
            if let LabelEnum::ConstraintEval(e) = lab {
                if e.pos() != c.pos() && (e.stamp() < c.stamp() || prefix.contains(e.pos())) {
                    if e.branch_taken() {
                        solver.assert(e.expr());
                    } else {
                        solver.assert_not(e.expr());
                    }
                }
            }
        }

        // `TieBreak.se`'s `pref`: the formula if it is satisfiable with `F`,
        // else its negation. `F` is a subset of the current graph's literals,
        // which are satisfiable, so `pref` is defined.
        c.branch_taken() == solver.sat_with(c.expr())
    }

    // this checks if the current graph is consistent
    // trivially true unless the semantics is Mailbox
    pub(crate) fn is_consistent(&self) -> bool {
        self.checker.is_consistent(&self.current.graph)
    }

    pub(crate) fn dropped_messages(&self) -> usize {
        self.current.graph.dropped_sends()
    }

    pub(crate) fn next_task(
        &mut self,
        runnable: &[(TaskId, usize)],
        _current: Option<TaskId>,
    ) -> Option<TaskId> {
        if self.is_stopped() {
            return None;
        }

        // If in replay mode, use the linearization to obtain the next thread
        // that must be executed
        if self.replay_info.replay_mode() {
            return self.replay_info.next_task().map(|tid| {
                self.to_task_id(tid)
                    .expect("task id not found in the execution graph!")
            });
        }

        // A conformance run or a probe picks by the selector (`P4-SELECTOR`
        // S1), a pure function of the graph over the `is_thread_runnable`
        // survivors; everything else is today's policy path, untouched.
        let next = if self.uses_selector() {
            #[cfg(test)]
            selector_picks_bump();
            let candidates: Vec<TaskId> = runnable
                .iter()
                .filter(|(t, i)| self.is_thread_runnable(t, i))
                .map(|(t, _)| t.to_owned())
                .collect();
            self.config.selector.pick(&self.current.graph, &candidates)
        } else {
            match self.config.schedule_policy {
                SchedulePolicy::LTR => runnable
                    .iter()
                    .find(|(t, i)| self.is_thread_runnable(t, i))
                    .map(|(t, _)| t.to_owned()),
                SchedulePolicy::Arbitrary => runnable
                    .sample(&mut self.rng, runnable.len())
                    .find(|(t, i)| self.is_thread_runnable(t, i))
                    .map(|(t, _)| t.to_owned()),
            }
        };
        if next.is_some() {
            return next;
        }

        // Nothing is runnable as things stand. A thread blocked on a join or
        // on a receive may have become enabled since — `unblock_ready` is the
        // only thing that notices, and it is safe during a probe because both
        // of its predicates require the thread's *last label* to be a `Block`,
        // which a parked thread's never is (its choice-point label was never
        // installed).
        let unblocked = self.unblock_ready(runnable);

        // If that freed nobody, the probe is over: every thread is parked,
        // genuinely blocked, or finished. Stop cleanly rather than letting the
        // runtime treat a graph full of parked threads as a deadlock.
        if unblocked.is_none() && self.probe.is_some() {
            self.stop();
        }
        unblocked
    }

    fn is_thread_runnable(&self, t: &TaskId, i: &usize) -> bool {
        let thread_id = self.to_thread_id(*t);

        // A thread parked at a choice point is done for this probe: its label
        // was never installed, so the graph cannot say it is waiting.
        if let Some(p) = &self.probe {
            if p.is_parked(&thread_id) {
                return false;
            }
        }

        let g = &self.current.graph;

        // runnable when:
        match g.thread_last(thread_id).unwrap() {
            // Either the last event is Block and
            // A parked thread never reaches this arm: parking installs no
            // label, so its last label is whatever preceded the choice point,
            // and the probe check above has already returned false for it.
            LabelEnum::Block(blab) => match blab.btype() {
                // it's an internal blocking and the instruction points
                // at least *2* instructions before it (see event_label::Block)
                BlockType::Join(_) | BlockType::Value(_, _) => (*i as u32) < blab.pos().index - 1,
                // it's a user blocking and the instruction points before it
                // A pruned execution is abandoned like a failed assume
                // (`conf-plan.md` §3 item 3): the instruction pointer points
                // at the blocked instruction, not before it.
                BlockType::Assume | BlockType::Assert | BlockType::ConfPrune => {
                    (*i as u32) < blab.pos().index
                }
            },
            // or the last event is not Block
            _ => true,
        }
    }

    fn unblock_ready(&mut self, runnable: &[(TaskId, usize)]) -> Option<TaskId> {
        let blocked = runnable
            .iter()
            .filter(|(t, _)| {
                let t = self.to_thread_id(*t);
                self.is_waiting_on_written(t) || self.is_waiting_on_finished(t)
            })
            .collect::<Vec<_>>();

        blocked
            .iter()
            .for_each(|task| self.current.graph.remove_last(self.to_thread_id(task.0)));

        // The second selector site (`P4-SELECTOR` S1): among the waiters whose
        // `Block` was just removed, the selector decides which installs first.
        if self.uses_selector() {
            #[cfg(test)]
            selector_picks_bump();
            let candidates: Vec<TaskId> = blocked.iter().map(|(t, _)| t.to_owned()).collect();
            return self.config.selector.pick(&self.current.graph, &candidates);
        }
        blocked.first().map(|(t, _)| t.to_owned())
    }

    /// `P4-SELECTOR` S1's predicate, narrowed by `MIN-ENGINES` E1: the selector
    /// is consulted by a probe and by a conformance run whose mode is not one
    /// of the plain-scheduled three (`ConfMode::plain_scheduling`: the
    /// stateful engine's two runs, the stateless engine's outer run and its
    /// sweeps), which take the config's `SchedulePolicy` path below — LTR by
    /// the scope predicate — building no candidate vector and cloning nothing.
    /// Plain `verify` and replay keep today's scheduling as before.
    fn uses_selector(&self) -> bool {
        self.probe.is_some() || self.conf.as_ref().is_some_and(|c| !c.mode().plain_scheduling())
    }

    fn is_waiting_on_written(&self, t: ThreadId) -> bool {
        // Known limitation under probe (backlog F32): this counts
        // `matching_stores` rather than running `Consistency::rfs`, and is
        // *stricter* than it on the cancelled-async-receive clause — a thread
        // blocked on a receive that could read a cancelled reader's send stays
        // asleep, and the probe loses that offer. It cannot be fixed by
        // rebuilding a `RecvMsg` here: a `Block` does not record the receive's
        // communication model, so the rebuilt label would be *laxer* instead.
        // Async/futures are outside conformance scope (conf-plan.md §1), which
        // is what makes the case unreachable for a valid specification.
        let g = &self.current.graph;
        if let LabelEnum::Block(blab) = g.thread_last(t).unwrap() {
            if let BlockType::Value(loc, min) = blab.btype() {
                let available = g
                    .matching_stores(loc)
                    .filter(|send| {
                        // We need to consider two cases:
                        // . Monitor reading from the send:
                        // . . We are monitoring it and we haven't read it already
                        send.can_be_monitor_read(&blab.pos()) ||
                            // . Plain read from the send:
                            // . . It is unread and the location *really* matches (not via monitoring)
                            (send.can_be_read_from(loc) &&
                                // disregard cancelled sends
                                !send.is_cancelled_wrt(blab.as_event_label()))
                    })
                    .count();
                available >= *min
            } else {
                false
            }
        } else {
            false
        }
    }

    fn is_waiting_on_finished(&self, t: ThreadId) -> bool {
        if let LabelEnum::Block(blab) = self.current.graph.thread_last(t).unwrap() {
            match blab.btype() {
                // B9: a thread stopped at a summarised assertion releases its joiners too.
                BlockType::Join(jlab) => {
                    self.current.graph.finished_threads.contains(jlab)
                        || self.stopped_at_assertion(*jlab).is_some()
                }
                // `ConfPrune` answers `false`, which is required rather than
                // merely acceptable: a `true` here would let `unblock_ready`
                // `remove_last` the `Block(ConfPrune)` and put the thread back
                // into handle mode, undoing the prune on that thread. Same for
                // `is_waiting_on_written` above. (conf-plan.md §3 item 3 — one
                // of the `BlockType` sites the compiler does not flag; found
                // by gate-4 round 2, m2, and not in criterion 3's list of
                // four.)
                _ => false,
            }
        } else {
            false
        }
    }

    fn block_exec(&mut self, bt: BlockType) {
        self.current.graph.thread_ids().iter().for_each(|&t| {
            self.add_to_graph(LabelEnum::Block(Block::new(
                self.current.graph.thread_last(t).unwrap().pos().next(),
                bt.clone(),
            )));
        });
    }

    fn stop(&mut self) {
        self.stop = true;
    }

    /// One conformance gate (`conf-plan.md` §4.1). Inert unless `conf` is set.
    ///
    /// The context is taken out of `self` for the call and put back: the gate
    /// needs `&mut ConfCtx` and `&ExecutionGraph` at the same time, and both
    /// live on `self`. Taking it also means a gate cannot re-enter itself —
    /// during the call `self.conf` is `None`, so any nested hook is inert.
    fn conf_gate(&mut self, gate: crate::conformance::ctx::Gate) {
        if self.threshold.is_some() {
            return;
        }
        self.conf_gate_at(gate, None)
    }

    /// `conf_gate` with the installed position, for the gated checker's gate
    /// sink (`P4-GATED` G1): the fresh gates pass the event they installed.
    fn conf_gate_at(&mut self, gate: crate::conformance::ctx::Gate, at: Option<Event>) {
        if self.threshold_stop().is_some() {
            return;
        }
        use crate::conformance::ctx::{Gate, GateAt, GateOutcome};
        // `MIN-ENGINES` E2-1: a growing gate returns at entry in the three
        // plain-scheduled modes (`ConfMode::plain_scheduling`) — no box take,
        // no counter, no branch test; the completion gate is untouched.
        if gate != Gate::Completion
            && self.conf.as_ref().is_some_and(|c| c.mode().plain_scheduling())
        {
            return;
        }
        let Some(mut ctx) = self.conf.take() else {
            return;
        };
        #[cfg(test)]
        gate_takes_bump();
        let site = at.map(|at| GateAt {
            at,
            revisit: None,
            source: None,
            outgoing_carry: None,
        });
        // The `MustState` goes with the graph, because §7.1's serialized half
        // is `ReplayInformation::create(sorted_graph, state, config)` and the
        // state is what the engine itself passes at `must.rs:702`. It is
        // borrowed here and cloned only on the reporting path, so a run that
        // reports nothing pays nothing for it (S5, blocked item **H**).
        let outcome = ctx.gate_at(gate, site, &self.current.graph, &self.current);
        if let crate::conformance::report::SearchEnd::Threshold(reason) = ctx.end() {
            self.threshold = Some(reason);
            self.stop();
            if let Some(cancel) = &self.threshold_cancel {
                cancel.stop_threshold(self.threshold.clone().unwrap());
            }
        }
        self.conf = Some(ctx);
        if outcome == GateOutcome::Prune {
            self.conf_prune();
        }
    }

    pub(crate) fn conf_active(&self) -> bool {
        self.conf.is_some()
    }

    /// §7.4, blocked item **G**: has a conformance report asked the outer loop
    /// to stop?
    ///
    /// **Inert when `conf` is `None`**, which is the whole of item H's first
    /// condition: the flag lives on `ConfCtx`, so an ordinary TraceForge run
    /// answers `false` through an `Option` test and nothing else.
    pub(crate) fn conf_stop_requested(&self) -> bool {
        self.conf.as_ref().is_some_and(|c| c.stop_requested())
    }

    /// `P4-GATED` G1: does this context end the run at `try_revisit`'s head
    /// once a stop is requested (true only for the gated checker's outer run;
    /// the closed engines are unchanged — F81)?
    pub(crate) fn conf_stops_revisits(&self) -> bool {
        self.conf.as_ref().is_some_and(|c| c.stops_revisits())
    }

    /// Record why the outer loop stopped (blocked item **B**: "the search
    /// completed" is a carried fact, never an inference). Inert when `conf` is
    /// `None`.
    pub(crate) fn conf_record_end(&mut self, end: crate::conformance::report::SearchEnd) {
        if let Some(conf) = self.conf.as_mut() {
            conf.record_end(end);
        }
    }

    pub(crate) fn conf_ctx(&self) -> Option<&crate::conformance::ctx::ConfCtx> {
        self.conf.as_deref()
    }

    /// End the conformance run's probe worker. See `ConfCtx::shutdown`.
    pub(crate) fn conf_shutdown(&mut self) {
        if let Some(conf) = self.conf.as_mut() {
            conf.shutdown();
        }
    }

    /// Which declared visible name, if any, a thread carries.
    ///
    /// Resolution goes through `obs::resolve_visible` — the one name path S2
    /// approved — rather than comparing the runtime task name, which is a
    /// different string and is absent for main.
    fn conf_visible_name(&self, tid: ThreadId) -> Option<String> {
        let conf = self.conf.as_ref()?;
        conf.visible()
            .iter()
            .find(|name| {
                matches!(
                    crate::conformance::obs::resolve_visible(&self.current.graph, name),
                    Ok(Some(t)) if t == tid
                )
            })
            .cloned()
    }

    /// §4.4: a failed `traceforge::assert` under conformance.
    ///
    /// **The split is by visibility, and only one side is a report.** A
    /// visible thread's failed assertion is a conformance report and prunes;
    /// an invisible one is neither, because the theorem does not speak about
    /// it — reporting it would claim a violation of something never promised,
    /// and pruning on it would cut a subtree for a reason the morphism cannot
    /// see.
    ///
    /// **The `Block(Assert)` goes in first**, before any prune, so that the
    /// blanket `Block(ConfPrune)` cannot hide it: `status_of` scans *all* of a
    /// thread's indices for an `Assert` rather than reading the last label, so
    /// the errored status survives the trailing block. (`check_blocked` does
    /// read the last label, so the *ending* is classified `ConfPrune` — which
    /// is accurate, pruning being what ended the execution, and the error's
    /// identity is carried by the report rather than by that classification.)
    ///
    /// **No counterexample file, and the report is not behind
    /// `is_consistent`.** Conformance replaces the persistence sink rather
    /// than writing one file per report; and F38 records that the consistency
    /// checker contributes nothing under this fragment, so filtering a
    /// conformance report through it could silently drop a real visible error.
    ///
    /// Runs under the `borrow_mut` `traceforge::assert` already holds, and
    /// takes no second borrow: re-entering through `Must::current()` or the
    /// `Rc<RefCell<Must>>` here would panic, not degrade.
    pub(crate) fn conf_assert_failure(
        &mut self,
        fallback_name: String,
        pos: Event,
        msg: Option<String>,
    ) {
        // **Visibility is resolved first, above the latch test** (gate-4
        // round 2, M1). The previous order returned early with
        // `fallback_name` — `lib.rs`'s *runtime task name* — which is a
        // different string from the declared visible name and is absent for
        // main, so the same thread appeared as `"main"` in the `Report` and as
        // `"main-thread-ThreadId(2)"` in the `Diagnostic` three statements
        // later, and S5 could not join the two. It also classified an
        // invisible thread's post-prune failure as `AfterPrune`, discarding a
        // distinction `Diagnostic`'s own doc says is two different claims.
        // Resolving first installs nothing, so it cannot reintroduce B1.
        let visible = self.conf_visible_name(pos.thread);

        // Nothing is installed once this execution has been pruned, and this
        // must come before `handle_block` (gate-4 round 1, B1 — a crash on
        // this very path, reachable from two statements).
        //
        // `conf_prune` appends a `Block(ConfPrune)` to every thread at
        // `thread_last(t).pos().next()`, which is exactly the position the
        // pruning thread's next `next_pos()` hands out — and `assert`
        // installs a label *without yielding first*. So `handle_block` found
        // `is_replay(pos)` true, took the replay branch, and
        // `validate_replay_event` compared expected `Block(ConfPrune)`
        // against actual `Block(Assert)`. The result was an abort reading
        // "Incorrect TraceForge Program … must be deterministic": a
        // conformance-internal defect reported to the user as a defect in the
        // user's own program.
        //
        // The failure is still *recorded*, as a diagnostic rather than a
        // second report (gate-4 round 1, m3 — the previous version dropped it
        // silently). The execution is already doomed and the report that
        // pruned it already names the occasion, so a second `Report` would
        // claim something about a graph that no longer exists; saying nothing
        // at all was the wrong end of that.
        if self.conf.as_ref().is_some_and(|c| c.is_pruned()) {
            let name = visible.unwrap_or(fallback_name);
            if let Some(conf) = self.conf.as_mut() {
                conf.record_after_prune(name, pos);
            }
            return;
        }

        self.handle_block(Block::assert(pos, msg));

        let Some(name) = visible else {
            if let Some(conf) = self.conf.as_mut() {
                conf.record_invisible_error(fallback_name, pos);
            }
            return;
        };

        let events: usize = self
            .current
            .graph
            .thread_ids()
            .into_iter()
            .map(|t| self.current.graph.thread_size(t))
            .sum();
        let Some(mut ctx) = self.conf.take() else {
            return;
        };
        // The graph and the state are captured **after** `handle_block`
        // installed the `Block(Assert)` at `pos`, which is what makes
        // `top_sort(Some(pos))` well defined for this report (§7.1's
        // serialized half; see `report::ReplaySnapshot`). That ordering is
        // load-bearing and is asserted in `s5_tests`.
        let outcome =
            ctx.report_visible_error(name, pos, events, &self.current, &self.current.graph);
        self.conf = Some(ctx);
        if outcome == crate::conformance::ctx::GateOutcome::Prune {
            self.conf_prune();
        }
    }

    /// §4.2: the prune. The report was recorded before this ran.
    ///
    /// **It blocks the execution; it does not unwind it.** Already-queued
    /// revisits at shallower stamps survive in `self.current.rqueue`, which is
    /// what makes this the draft's DFS prune rather than a wholesale
    /// abandonment — `block_exec` and `stop` touch neither the queue nor the
    /// saved states.
    ///
    /// The thread that triggered the prune keeps running its own user code
    /// until it next yields, exactly as it does after `pick_revisit`'s
    /// `block_exec(Assume)` — `next_task` returns `None` once stopped, so the
    /// execution ends at the next scheduling point. Labels added in that
    /// window land after the `Block`s and are dropped with the graph, since
    /// every surviving revisit rebuilds from a view that predates the prune.
    /// The gate itself cannot fire again in that window: `ConfCtx` latches
    /// `pruned`, which also keeps status extraction away from a pruned graph.
    fn conf_prune(&mut self) {
        // **The invariant that keeps B1's whole class closed, stated because
        // nothing asserts it** (gate-4 round 2, m5): every in-scope construct
        // yields to the scheduler before installing a label, and `next_task`
        // returns `None` once `stop` is set, so no label is added on any
        // thread after this returns. `traceforge::assert` is the one
        // exception — it installs without yielding — and `conf_assert_failure`
        // handles it explicitly.
        //
        // If that ever stops holding, the symptom is B1's: a label arriving at
        // a position `block_exec` already wrote. `blocks_are_compatible` now
        // names that honestly for a `Block` actual; a **non-`Block`** actual
        // would still fall to `compare_for_replay`'s generic tail and render
        // as "Incorrect TraceForge Program … must be deterministic". A sweep
        // of thirteen in-scope constructs placed immediately after a prune
        // found none that gets there today.
        self.block_exec(BlockType::ConfPrune);
        self.stop();
    }

    fn unstop(&mut self) {
        self.stop = false;
    }

    fn is_stopped(&self) -> bool {
        self.stop
            || self.threshold.is_some()
            || self.threshold_cancel.as_ref().is_some_and(|c| c.threshold().is_some())
    }

    /// Check if the execution is blocked. Return None if it's not blocked, or Some(Block)
    /// to tell why it is blocked.
    fn check_blocked(&mut self) -> Option<BlockType> {
        self.current.graph.check_blocked()
    }

    /// `complete_execution` is invoked when a particular single execution has finished.
    /// `complete_execution` returns false if there is another execution to do, or
    /// true if there is nothing more to explore.
    ///
    /// It takes a Rc<RefCell<Must>>, rather than &mut self, because it needs
    /// the ability to call into Must model code (the monitor on_stop) while
    /// not holding a reference to entire Must object.
    pub(crate) fn complete_execution(must: &Rc<RefCell<Must>>) -> bool {
        let threshold = must.borrow().threshold_stop();
        if let Some(reason) = threshold {
            must.borrow_mut().conf_record_end(
                crate::conformance::report::SearchEnd::Threshold(reason),
            );
            return true;
        }
        // §4.1's completion gate — the draft's `e = ⊥` case, and the **only**
        // gate that may pass `outer_complete = true` (§5.5, owner ruling
        // 2026-09-12).
        //
        // **It runs before `check_blocked`, not after it.** §3 item 2 says
        // "before counting", and the counting is `record_ending_telemetry`
        // below — but placing the gate between the two would make a prune here
        // invisible: `maybe_block` would already have been computed as `None`,
        // so `record_ending_telemetry` would increment `EXECS` rather than
        // `BLOCKED` (counting a pruned execution as *complete*, the opposite
        // of §4.2), the `EndCondition` match would take `AllThreadsCompleted`
        // and never reach the `ConfPrune` arm, and `stop()` would be undone by
        // `unstop()` further down. Running first, the prune's `Block(ConfPrune)`
        // labels are in the graph when `check_blocked` reads it, and all three
        // follow correctly.
        //
        // The borrow is taken and released per statement, as everything else
        // in this function does: nothing may be held across
        // `call_on_stop_on_monitors`.
        must.borrow_mut()
            .conf_gate(crate::conformance::ctx::Gate::Completion);
        let threshold = must.borrow().threshold_stop();
        if let Some(reason) = threshold {
            must.borrow_mut().conf_record_end(
                crate::conformance::report::SearchEnd::Threshold(reason),
            );
            return true;
        }
        let maybe_block = must.borrow_mut().check_blocked();
        let exceeded_max_executions = must.borrow_mut().record_ending_telemetry(&maybe_block);

        let condition = match maybe_block {
            None => EndCondition::AllThreadsCompleted,
            Some(block) => match block {
                // `ConfPrune` is classified with the blocked arm per §3 item
                // 3. It is **not** folded in silently: the conformance report
                // that caused the prune was recorded before `conf_prune` ran,
                // so the ending's identity is carried by the sink, not by this
                // classification. Monitors are the only consumers that could
                // observe the difference and §9 rejects them in scope.
                BlockType::Assume | BlockType::Assert | BlockType::ConfPrune => {
                    EndCondition::FailedAssumption
                }
                BlockType::Value(_, _) | BlockType::Join(_) => EndCondition::Deadlock,
            },
        };

        Must::call_on_stop_on_monitors(must, &condition);
        must.borrow_mut().published_values.clear();
        must.borrow_mut().call_telemetry_after(&condition);

        if exceeded_max_executions {
            // Peek only: chunked callers resume from these exact queues.
            let end = if must.borrow().has_pending_work() {
                let n = must.borrow().config().max_iterations.unwrap_or(0);
                crate::conformance::report::SearchEnd::MaxIterations(n)
            } else {
                crate::conformance::report::SearchEnd::StateSpaceExhausted
            };
            must.borrow_mut().conf_record_end(end);
            // The execution is over here too. A chunked caller (the parallel driver) resumes with `try_revisit`
            // and `begin_execution`, neither of which clears the stop flag, so close the execution as the path
            // below does: a stop set by this execution (a prune) must not end the next one before its first step.
            if let Some(conf) = must.borrow_mut().conf.as_mut() {
                conf.end_execution();
            }
            must.borrow_mut().unstop();
            return true; // no more executions.
        }

        // The execution is over. Clearing the prune latch here rather than
        // only at `begin_execution` is what keeps the revisit-apply gate live
        // for the first alternative popped after a prune (developer's F-B):
        // `try_revisit` runs below, before any next execution begins.
        if let Some(conf) = must.borrow_mut().conf.as_mut() {
            conf.end_execution();
        }
        must.borrow_mut().unstop();

        // §7.4's stop-at-first, **blocked item G's ruling**: one flag, tested
        // where the loop decides to continue.
        //
        // `explore` (`lib.rs:738-757`) is an unconditional loop with one exit,
        // this function, which returned `true` in exactly two ways before S5 —
        // `max_iterations` above, or `!try_revisit()` below. There was no hook
        // by which a report could stop it; `stop()`/`is_stopped()` are
        // per-execution and undone by `unstop()` two lines up.
        //
        // It is tested **before** `try_revisit`, not by draining the queue: a
        // drained queue is indistinguishable from an exhausted one, and that
        // is precisely the distinction the verdict has to carry.
        if must.borrow().conf_stop_requested() {
            must.borrow_mut()
                .conf_record_end(crate::conformance::report::SearchEnd::StoppedAtFirstReport);
            return true;
        }

        let more = must.borrow_mut().try_revisit();
        if !more {
            // The revisit path also establishes that the search completed.
            must.borrow_mut()
                .conf_record_end(crate::conformance::report::SearchEnd::StateSpaceExhausted);
        }
        !more
    }

    // Conservative: even only infeasible or gate-pruned entries mean budget.
    // Do not call try_revisit: it consumes work needed by chunked callers.
    fn has_pending_work(&self) -> bool {
        !self.current.rqueue.is_empty() || !self.states.is_empty()
    }

    fn record_ending_telemetry(&mut self, maybe_block: &Option<BlockType>) -> bool {
        // Debug: print events that were not replayed during this execution.
        let unreplayed = &self.current.graph.unreplayed_events;
        if !unreplayed.is_empty() {
            let mut sorted: Vec<_> = unreplayed.iter().collect();
            sorted.sort();
            debug!("[DEBUG] Unreplayed events ({}):", sorted.len());
            for ev in &sorted {
                let label = self.current.graph.label(**ev);
                debug!("  {} -> {}", ev, label);
            }
        } else {
            debug!("[DEBUG] All events were replayed.");
        }
        let elapsed = Instant::now() - self.started_at;
        // B9 (`count --assertions-as-err`): an execution whose failed assertions are all outside
        // main. Scanned only under the option, on every consistent ending (cheap and exact,
        // whether the stopped thread's `Block(Assert)` ends the execution as blocked or not); and
        // `check_blocked` names only the first block it meets.
        if self.config.assertions_as_err && self.is_consistent() {
            let (other, in_main) =
                crate::conformance::interchange::assert_threads(&self.current.graph);
            if other && !in_main {
                self.telemetry.counter(ASSERTS.to_owned());
            }
        }
        if maybe_block.is_some() {
            if self.is_consistent() {
                self.telemetry.counter(BLOCKED.to_owned()); // increment BLOCKED
                let event_count: usize = self
                    .current
                    .graph
                    .threads
                    .iter()
                    .map(|t| t.labels.len())
                    .sum();
                if event_count > self.max_graph_events {
                    self.max_graph_events = event_count;
                }
                if self.config.verbose >= 2 {
                    println!("One more blocked execution");
                    println!("{}", self.print_graph(None));
                    println!("Finished printing graph");
                }
            }
        } else if self.is_consistent() {
            self.telemetry.counter(EXECS.to_owned()); // increment EXECS
            let event_count: usize = self
                .current
                .graph
                .threads
                .iter()
                .map(|t| t.labels.len())
                .sum();
            if event_count > self.max_graph_events {
                self.max_graph_events = event_count;
            }
            self.print_turmoil_trace();
            if self.config.verbose >= 1 {
                println!("One more complete execution");
                println!("{}", self.print_graph(None));
            }
        }

        let num_execs = self.telemetry.read_counter(EXECS.to_owned()).unwrap_or(0);
        let num_blocked = self.telemetry.read_counter(BLOCKED.to_owned()).unwrap_or(0);
        let num_total = num_execs + num_blocked;
        self.report_progress(num_execs, num_blocked, elapsed);

        if let Some(n) = self.config.max_iterations {
            if n <= num_total {
                if self.has_pending_work() && !crate::quiet() {
                    println!("Stopping exploration because max_iterations was reached.");
                }
                return true; // done
            }
        }

        false // not done
    }

    pub(crate) fn report_progress(
        &self,
        num_execs: u64,
        num_blocked: u64,
        elapsed: std::time::Duration,
    ) {
        let num_total = num_execs + num_blocked;
        #[cfg(test)]
        crate::progress_tests::observe_ending(self, num_total);
        let speed: String = if elapsed.as_secs() < 5 {
            "".to_string()
        } else {
            format!(" ({:.2}/sec)", num_total as f64 / elapsed.as_secs() as f64)
        };
        let progress_desc = format!(
            "Executions attempted so far: {} total {} finished normally {} blocked{}.",
            num_total, num_execs, num_blocked, speed
        );

        if self.config.progress_report == usize::MAX {
            return;
        }
        if self.config.progress_report > 0 {
            if num_total.is_multiple_of(self.config.progress_report as u64) {
                crate::print_progress(&progress_desc, false, true);
                crate::print_progress(&progress_desc, true, true);
            }
        } else if Self::should_report(num_total) {
            crate::print_progress(&progress_desc, false, false);
        }
    }

    pub(crate) fn should_report(n: u64) -> bool {
        if n == 0 {
            return false;
        }
        // Cap at every 1M once we reach that scale
        if n >= 1_000_000 {
            return n.is_multiple_of(1_000_000);
        }
        // Below that, use P-style: report at 1,2,..,9, 10,20,..,90, 100,200,..,900, etc.
        let mut p = n;
        while p.is_multiple_of(10) {
            p /= 10;
        }
        p < 10
    }

    /// All of the monitors on_stop functions and return an error if there is one.
    fn call_on_stop_on_monitors(must: &Rc<RefCell<Must>>, condition: &EndCondition) {
        // Allow panics in Monitor::on_stop to be caught.
        let _guard = init_panic_hook();

        if condition == &EndCondition::FailedAssumption {
            // Don't execute the monitor's on_stop since an assumption failed.
            return;
        }

        // Extract all of the monitors from the must.monitor's BTree.
        let mut monitors: Vec<MonitorInfo> = vec![];
        let mut mustp = must.borrow_mut();
        while let Some((_, monitor_info)) = mustp.monitors.pop_first() {
            if !mustp
                .current
                .graph
                .finished_threads
                .contains(&monitor_info.thread_id)
            {
                monitors.push(monitor_info);
            }
        }
        drop(mustp);

        let published_values = must.borrow().published_values.clone();
        let execution_end = ExecutionEnd {
            condition: condition.clone(),
            published_values,
            _unused_lifetime: PhantomData,
        };

        // Run the on_stop function for any monitors that did not already get terminated.
        // Note that we are not holding the lock on Must because we extracted the
        // monitors earlier.
        for monitor_info in monitors {
            let mut monitor = monitor_info.monitor_struct.lock().unwrap();
            let res = (*monitor).on_stop(&execution_end);
            if let Err(msg) = res {
                // Store the replay information first.
                must.borrow_mut().store_replay_information(None);
                println!("{}", must.borrow_mut().print_graph(None));
                std::io::stderr().flush().unwrap();
                panic!(
                    "\u{1b}[1;31mA monitor returned the message: {}\u{1b}[0m",
                    msg
                );
            }
        }
    }

    fn call_telemetry_after(&mut self, condition: &EndCondition) {
        // run all registered on-stop handlers with end condition and coverage information
        // This is not ideal that we are locking Must while calling them; we can't
        // generate a counterexample if they panic. OTOH, the callbacks should not.
        // A monitor provides a general solution for generating a counterexample at the end of
        // an execution.
        for cb in &mut self
            .config
            .callbacks
            .lock()
            .expect("Could not lock callbacks")
            .iter_mut()
        {
            cb.after(
                self.telemetry.coverage.current_eid(),
                condition,
                self.telemetry.coverage.export_current().into(),
            );
        }

        // Clean up per-execution coverage data after observers have been notified
        self.telemetry.coverage.cleanup_current_execution();
    }

    fn visit_rfs(&mut self, pos: Event, blocking: bool) -> Option<Val> {
        let mut rfs = self.checker.rfs(
            &self.current.graph,
            self.current.graph.recv_label(pos).unwrap(),
            self.is_monitor(&pos),
        );

        self.filter_symmetric_rfs(&mut rfs, pos);

        // At this point, we have handled all the cases for nonblocking receive
        // so we know blocking == true
        if !blocking {
            if !rfs.is_empty() {
                if self.config.mode == ExplorationMode::Estimation {
                    self.telemetry
                        .histogram(EXECS_EST.to_owned(), (rfs.len() + 1) as f64);

                    let idx = self.rng.random_range(0..=rfs.len());

                    info!("| Choosing {} out of {}", idx, rfs.len());

                    if idx < rfs.len() {
                        self.current.graph.change_rf(pos, Some(rfs[idx]));
                    } else {
                        self.current.graph.change_rf(pos, None);
                    }
                    return self.current.graph.val_copy(pos);
                } else {
                    rfs.iter().for_each(|&rf| {
                        push_worklist(
                            &mut self.current.rqueue,
                            self.current.graph.label(pos).stamp(),
                            RevisitEnum::new_forward(pos, rf),
                        );
                    });
                }
            }
            self.current.graph.change_rf(pos, None);
            // §4.1's fresh-add gate for a receive, ⊥ case: the receive is
            // installed and reads nothing.
            self.conf_gate_at(crate::conformance::ctx::Gate::FreshRecv, Some(pos));
            return self.current.graph.val_copy(pos);
        }

        if !rfs.is_empty() {
            if self.config.mode == ExplorationMode::Estimation {
                self.telemetry
                    .histogram(EXECS_EST.to_owned(), rfs.len() as f64);

                let idx = self.rng.random_range(0..=(rfs.len() - 1));

                info!("| Choosing {} out of {}", idx, rfs.len());

                self.current.graph.change_rf(pos, Some(rfs[idx]));
            } else {
                debug!("Forward revisits at {}: {:?}", pos, rfs);
                self.current.graph.change_rf(pos, Some(rfs[0]));
                rfs.iter().skip(1).for_each(|&rf| {
                    push_worklist(
                        &mut self.current.rqueue,
                        self.current.graph.label(pos).stamp(),
                        RevisitEnum::new_forward(pos, rf),
                    );
                });
            }
            // §4.1's fresh-add gate for a receive, canonical-rf case.
            //
            // **Which of `visit_rfs`'s two callers this serves.**
            // `handle_recv` calls it at two sites; the first is inside
            // `if self.probe_active()`, and `probe_active()` is
            // `self.probe.is_some()`, so that site is unreachable on the outer
            // conformance run — which has `conf` set and `probe` unset. Gating
            // inside `visit_rfs` therefore fires exactly once per fresh
            // receive on the run that matters.
            //
            // **Why the gate is here and not at the caller.** The ⊥ case and
            // the no-candidate blocked case are indistinguishable from the
            // returned `Option<Val>` — both are `None` — and only the
            // installed label separates them (`recv_label` is `Some` for ⊥ and
            // `None` after the `Block(Value)` overwrite below). A caller-side
            // gate keyed on `val.is_some()` would fire on a blocked receive or
            // miss a real ⊥. Sitting on the two branches that install a
            // receive makes the distinction structural.
            //
            // **It does precede `register_recv`**, unlike the send gate, which
            // §4.1 places after `register_send` on the ground that otherwise
            // "the graph it sees is not the graph `Step` sees" (gate-4 review,
            // m4). Harmless today, and *contingently* so: nothing in
            // `conformance/` reads `ExecutionGraph::recvs` — `Cover` consumes
            // the graph through `wobs` and the morphism, which read labels and
            // `porf`. The day anything downstream does, §7.3's triage being
            // the obvious candidate, this gate hands it a graph missing the
            // receive it just gated. Recorded for S5 rather than moved now.
            self.conf_gate_at(crate::conformance::ctx::Gate::FreshRecv, Some(pos));
            self.current.graph.val_copy(pos)
        } else {
            // Overwrites RecvMsg
            self.add_to_graph(LabelEnum::Block(Block::new(
                pos,
                BlockType::Value(
                    self.current
                        .graph
                        .recv_label(pos)
                        .unwrap()
                        .recv_loc()
                        .clone(),
                    1,
                ),
            )));
            None
        }
    }

    fn visit_inbox_rfs(&mut self, pos: Event) -> Vec<Option<Val>> {
        let ilab = self.current.graph.inbox_label(pos).unwrap().clone();
        let rfs = self.checker.inbox_rfs(&self.current.graph, &ilab);

        let min = ilab.min();
        let max = ilab.max();

        // If even the maximum feasible size cannot satisfy `min`, this inbox blocks.
        let upper = max.map_or(rfs.len(), |m| m.min(rfs.len()));
        if min > upper {
            self.add_to_graph(LabelEnum::Block(Block::new(
                pos,
                BlockType::Value(ilab.recv_loc().clone(), min),
            )));
            return Vec::new();
        }

        let mut combinations = compute_inbox_possible_subsets_from_rfs(&rfs, min, max, None);

        // Canonical inbox read used by the base execution:
        // non-blocking inbox reads {}, otherwise read the first `min` coherent sends.
        // All other feasible subsets are explored through forward revisits.
        let canonical = if ilab.is_non_blocking() {
            Vec::new()
        } else {
            rfs.iter().take(min).cloned().collect::<Vec<_>>()
        };

        combinations.retain(|subset| *subset != canonical);

        // Remaining subsets are explored through forward inbox revisits.
        for subset in combinations.drain(..) {
            push_worklist(
                &mut self.current.rqueue,
                self.current.graph.label(pos).stamp(),
                RevisitEnum::new_forward_inbox(pos, subset),
            );
        }

        if canonical.is_empty() {
            self.current.graph.change_inbox_rfs(pos, None);
        } else {
            self.current
                .graph
                .change_inbox_rfs(pos, Some(canonical.clone()));
        }

        self.inbox_vals_copy(pos)
    }

    fn inbox_vals_copy(&self, pos: Event) -> Vec<Option<Val>> {
        match self.current.graph.vals_copy(pos) {
            Some(vs) => vs.into_iter().map(Some).collect(),
            None => Vec::new(),
        }
    }

    fn is_maximal_extension(&self, rev: &Revisit) -> bool {
        let g = &self.current.graph;
        let recv_stamp = g.label(rev.pos).stamp();

        let mut prefix = VectorClock::new();
        match &rev.rev {
            RevisitPlacement::Default(s) => prefix.update(g.send_label(*s).unwrap().porf()),
            RevisitPlacement::Inbox(sends) => {
                for &s in sends {
                    prefix.update(g.send_label(s).unwrap().porf());
                }
            }
        }

        // Any receive/inbox outside this protected prefix must remain maximal.
        for thread in g.threads.iter() {
            let i = thread
                .labels
                .partition_point(|lab| lab.stamp() <= recv_stamp || prefix.contains(lab.pos()));
            if thread.labels[i..]
                .iter()
                .any(|lab| !self.is_maximal(lab, rev))
            {
                return false;
            }
        }
        true
    }

    // computing the set of backward revisits for the send at position "pos"
    fn calc_revisits(&mut self, pos: Event) {
        let slab = self.current.graph.send_label(pos).unwrap();
        let stamp = slab.stamp();
        let g = &self.current.graph;

        info!(
            "[revisit/backward] computing revisits for send {} (thread {})",
            pos,
            slab.pos().thread
        );

        // Respect symmetry for plain receives, but keep symmetric sends if any inbox could read them.
        if self.config.symmetry {
            let flab = self.current.graph.thread_first(slab.pos().thread).unwrap();
            if flab.sym_id().is_some() && self.is_prefix_symmetric(flab.sym_id(), pos) {
                let has_inbox = g
                    .rev_matching_recvs(slab)
                    .any(|rl| matches!(rl, RecvLike::Inbox(_)));
                if !has_inbox {
                    return;
                }
            }
        }

        let send_porf = slab.porf();

        let mut revs: Vec<RevisitEnum> = Vec::new();

        for rl in g.rev_matching_recvs(slab) {
            // Revisits are only for receives/inboxes not already in send's porf prefix.
            if send_porf.contains(rl.pos()) {
                continue;
            }

            match rl {
                RecvLike::RecvMsg(r) => {
                    let rev = Revisit::new(r.pos(), pos);
                    if !self.is_maximal_recv(r, &rev) {
                        break;
                    }
                    if self
                        .checker
                        .is_revisit_consistent(g, r, slab, self.is_monitor(&r.pos()))
                        && self.is_maximal_extension(&rev)
                    {
                        revs.push(RevisitEnum::BackwardRevisit(Revisit::new(r.pos(), pos)));
                    }
                }
                RecvLike::Inbox(i) => {
                    let seed_rev = Revisit::new_inbox(i.pos(), vec![pos]);
                    // Backward revisits are generated only from maximal inbox events.
                    if !self.is_maximal_inbox(i, &seed_rev) {
                        break;
                    }

                    // collect candidate sends (including this new send), dedup
                    let mut cands: Vec<Event> = g
                        .matching_stores(i.recv_loc())
                        .map(|s| s.pos())
                        .filter(|&e| !g.send_label(e).unwrap().is_dropped())
                        .collect();
                    if !cands.contains(&pos) {
                        cands.push(pos);
                    }
                    cands.sort();
                    cands.dedup();

                    // Enumerate only subsets that include the freshly added send.
                    for mut subset in
                        compute_inbox_possible_subsets_from_rfs(&cands, i.min(), i.max(), Some(pos))
                    {
                        Consistency::normalize_event_set(&mut subset);
                        // Only generate the subset when the freshly added send
                        // is the owner (newest send in the subset).
                        if Consistency::inbox_owner(&self.current.graph, &subset) != Some(pos) {
                            continue;
                        }
                        info!(
                            "  [revisit/backward] inbox {} subset {}",
                            i.pos(),
                            self.fmt_event_set(&subset)
                        );
                        let rev_inbox = Revisit::new_inbox(i.pos(), subset.clone());
                        // Paper-style inbox revisit condition:
                        // keep only subsets that are consistent and preserve maximality.
                        if self.checker.is_revisit_consistent_inbox(g, i, &subset)
                            && self.is_maximal_inbox(i, &rev_inbox)
                            && self.is_maximal_extension(&rev_inbox)
                        {
                            revs.push(RevisitEnum::BackwardRevisit(rev_inbox));
                        }
                    }
                }
            }
        }

        // Estimation mode currently samples backward revisits for plain receives only
        if self.config.mode == ExplorationMode::Estimation {
            let recv_revs: Vec<Event> = revs
                .iter()
                .filter_map(|item| {
                    let RevisitEnum::BackwardRevisit(r) = item else {
                        return None;
                    };
                    match &r.rev {
                        RevisitPlacement::Default(send) if *send == pos => Some(r.pos),
                        _ => None, // TODO: support inbox in estimation mode.
                    }
                })
                .collect();

            self.pick_revisit(recv_revs, pos);
            return;
        }

        for rev in revs {
            info!(
                "  [revisit/backward] enqueue {}",
                self.fmt_revisit_item(&rev)
            );
            push_worklist(&mut self.current.rqueue, stamp, rev);
        }
    }

    // Return whether lab reads from a stamp-later send that would
    // be deleted from the revisit.
    fn revisited_by_deleted(&self, rlab: &RecvMsg, rev: &Revisit) -> bool {
        let g = &self.current.graph;
        // Union of PORF prefixes of the chosen sends for this revisit.
        let mut target_prefix = VectorClock::new();
        match &rev.rev {
            RevisitPlacement::Default(send) => {
                target_prefix.update(g.send_label(*send).unwrap().porf());
            }
            RevisitPlacement::Inbox(sends) => {
                for &s in sends {
                    target_prefix.update(g.send_label(s).unwrap().porf());
                }
            }
        }
        rlab.rf().is_some_and(|rf| {
            let stamp = g.label(rf).stamp();
            // Reads from stamp-later
            stamp > rlab.stamp() &&
                // Deleted from revisit:
                // stamp-after rev.pos
                stamp > g.label(rev.pos).stamp() &&
                // and not porf-before rev.rev
                !target_prefix.contains(rf)
        })
    }

    fn inbox_revisited_by_deleted(&self, lab: &Inbox, rev: &Revisit) -> bool {
        let g = &self.current.graph;
        // Union of PORF prefixes of the chosen sends for this revisit
        let mut target_prefix = VectorClock::new();
        match &rev.rev {
            RevisitPlacement::Inbox(sends) => {
                for &s in sends {
                    target_prefix.update(g.send_label(s).unwrap().porf());
                }
            }
            RevisitPlacement::Default(send) => {
                target_prefix.update(g.send_label(*send).unwrap().porf());
            }
        }

        match lab.rfs() {
            None => false, // nothing to delete
            Some(rfs) => rfs.iter().any(|&rf| {
                if !g.contains(rf) {
                    return false;
                }
                let rf_stamp = g.label(rf).stamp();
                // A chosen inbox read is "deleted" when it is later than both inbox and revisited
                // event and is not preserved by the revisit prefix.
                rf_stamp > lab.stamp()
                    && rf_stamp > g.label(rev.pos).stamp()
                    && !target_prefix.contains(rf)
            }),
        }
    }

    fn reads_tiebreaker(&self, rlab: &RecvMsg, rev: &Revisit) -> bool {
        self.checker
            .reads_tiebreaker(&self.current.graph, rlab, rev, self.is_monitor(&rlab.pos()))
    }

    fn inbox_reads_tiebreaker(&self, ilab: &Inbox, rev: &Revisit) -> bool {
        self.checker
            .inbox_reads_tiebreaker(&self.current.graph, ilab, rev)
    }

    fn is_monitor(&self, recv: &Event) -> bool {
        self.monitors.contains_key(&recv.thread)
    }

    fn is_maximal_recv(&self, rlab: &RecvMsg, rev: &Revisit) -> bool {
        // Revisitable flag is a (faster) alternative to checking
        // if the sends deleted by a revisit are read by a stamp-earlier receive.
        !self.revisited_by_deleted(rlab, rev)
            && rlab.is_revisitable()
            && self.reads_tiebreaker(rlab, rev)
    }

    fn is_maximal_inbox(&self, ilab: &Inbox, rev: &Revisit) -> bool {
        // Inbox maximality follows the same structure as receive maximality:
        // no deleted later reads, still revisitable, and canonical reads tiebreaker holds.
        !self.inbox_revisited_by_deleted(ilab, rev)
            && ilab.is_revisitable()
            && self.inbox_reads_tiebreaker(ilab, rev)
    }

    fn is_maximal(&self, lab: &LabelEnum, rev: &Revisit) -> bool {
        match lab {
            LabelEnum::RecvMsg(rlab) => self.is_maximal_recv(rlab, rev),
            LabelEnum::Inbox(ilab) => self.is_maximal_inbox(ilab, rev),
            // Predetermined CToss events are always maximal: they are not branching
            // points, so no forward revisit exists to discover blocked backward revisits.
            LabelEnum::CToss(ctlab) => {
                ctlab.is_predetermined() || ctlab.result() == ctlab.maximal()
            }
            // Instead of checking if a send is read by a stamp-earlier receive,
            // we handle this via the revisitable flag on the corresponding receive.
            LabelEnum::SendMsg(slab) => !slab.is_dropped(),
            LabelEnum::Choice(chlab) => chlab.result() == *chlab.range().end(),
            #[cfg(feature = "symbolic")]
            LabelEnum::ConstraintEval(c) => self.is_maximal_constraint(c, rev),
            #[cfg(feature = "symbolic")]
            LabelEnum::SymbolicVar(_) => true,
            _ => true,
        }
    }

    fn filter_symmetric_rfs(&self, rfs: &mut Vec<Event>, pos: Event) {
        assert!(self.current.graph.is_recv(pos) || self.current.graph.is_inbox(pos));

        let mut sym_rfs = HashSet::new();
        for rf in rfs.iter() {
            let blab = self.current.graph.thread_first(rf.thread).unwrap();
            if blab.sym_id().is_some()
                && rfs.iter().any(|rf2| {
                    rf2 != rf
                        && rf2.thread == blab.sym_id().unwrap()
                        && self.is_prefix_symmetric(blab.sym_id(), *rf)
                        && self.current.graph.label(*rf2).stamp()
                            < self.current.graph.label(*rf).stamp()
                })
            {
                sym_rfs.insert(*rf);
            }
        }
        rfs.retain(|rf| !sym_rfs.contains(rf));
    }

    fn is_prefix_symmetric(&self, sym_id: Option<ThreadId>, pos: Event) -> bool {
        if sym_id.is_none() {
            return false;
        }
        let tid = pos.thread;
        let sym_id = sym_id.unwrap();
        let sym_size = self.current.graph.thread_size(sym_id);
        let index = pos.index;
        if sym_size <= (index as usize) {
            return false;
        }
        (1..index).all(|i| {
            let lab = self.current.graph.label(Event::new(tid, i));
            let sym_lab = self.current.graph.label(Event::new(sym_id, i));
            match (lab, sym_lab) {
                // Two receives cannot be reading from the same send, so this
                // is false (unless they both timeout).
                // Checking for same-value, however, is not sound (see `symmetry_reduction.rs` test).
                (LabelEnum::RecvMsg(a), LabelEnum::RecvMsg(b)) => a.rf() == b.rf(),
                _ => true,
            }
        })
    }

    fn add_to_graph(&mut self, lab: LabelEnum) -> Event {
        let tid = lab.thread();
        let tindex = self.current.graph.thread_size(tid);
        #[cfg(test)]
        crate::largeprint_tests::before_label(self);
        if tindex > self.config.thread_threshold as usize {
            if self.threshold.is_none() {
                let thread = self.current.graph.thread_name(tid)
                    .map(str::to_owned)
                    .unwrap_or_else(|| tid.to_string());
                self.threshold = Some(crate::ThresholdStop {
                    thread,
                    limit: self.config.thread_threshold,
                });
                if let Some(cancel) = &self.threshold_cancel {
                    cancel.stop_threshold(self.threshold.clone().unwrap());
                }
            }
            self.conf_record_end(crate::conformance::report::SearchEnd::Threshold(
                self.threshold.clone().unwrap(),
            ));
            if self.warn_limit > 0 {
                #[cfg(test)]
                crate::largeprint_tests::crossing(self);
                self.warn(&format!(
                    "Large thread size {} events)! Is the test bounded?",
                    tindex
                ));
                if self.config.dump_large_graph {
                    eprintln!("Printing the large graph:");
                    println!("{}", self.print_graph(None));
                }
            }
            self.stop();
        }
        let pos = self.current.graph.add_label(lab);
        self.checker.calc_views(&mut self.current.graph, pos);
        pos
    }

    /// Recover data that was Default'd either
    /// a) during (de)serialization (counterexample replay, look for `#[serde(skip)]`, or
    /// b) explicitly (revisit replay, look for `set_pending()`)
    ///
    /// # Do not add a `CToss` arm without reading this
    ///
    /// There is no `CToss` arm below, and **conformance depends on that absence**
    /// (`plan/traceForge/backlog/flaws.md` **F36**). Adding one is exactly what an
    /// editor would do to make replay more faithful, and it would silently break the
    /// conformance search.
    ///
    /// The chain: `conformance::install_nondet` writes a chosen value into an installed
    /// `CToss`; the next probe replays that prefix and re-executes the choice point,
    /// rolling a **fresh** `gen_bool()`; `compare_for_replay`'s `CToss` arm accepts the
    /// new label without comparing results; and the installed value then survives only
    /// because nothing here overwrites it with the re-executed one. A `CToss` arm that
    /// called `recover_lost` would take the fresh random value at every replayed choice
    /// point, and the symptom would be **a conformance verdict that changes run to
    /// run** rather than an error — the worst failure mode available, because it looks
    /// like flakiness rather than like a bug.
    ///
    /// If a `CToss` arm is genuinely needed, the reliance has to be removed first:
    /// conformance needs an explicit "this value is installed, do not re-roll" path,
    /// not the current accident.
    fn recover_lost_data(&mut self, label: LabelEnum) {
        let g = &mut self.current.graph;
        let pos = label.pos();
        match g.label_mut(pos) {
            LabelEnum::RecvMsg(rlab) => {
                if self.replay_info.replay_mode() {
                    if let LabelEnum::RecvMsg(new_rlab) = label {
                        rlab.recover_lost(new_rlab);
                    } else {
                        unreachable!();
                    }
                }
            }
            LabelEnum::Inbox(ilab) => {
                if let LabelEnum::Inbox(new_ilab) = label {
                    ilab.recover_lost(new_ilab);
                } else {
                    unreachable!();
                }
            }
            LabelEnum::SendMsg(slab) => {
                if let LabelEnum::SendMsg(new_slab) = label {
                    if self.replay_info.replay_mode() {
                        slab.recover_lost(new_slab);
                    } else {
                        slab.recover_val(new_slab);
                    }
                } else {
                    unreachable!();
                }
            }
            LabelEnum::End(elab) => {
                if let LabelEnum::End(new_elab) = label {
                    if self.replay_info.replay_mode() {
                        elab.recover_lost(new_elab);
                    } else {
                        elab.recover_result(new_elab);
                    }
                } else {
                    unreachable!();
                }
            }
            _ => {}
        }
        // Do *not* recover cache during trace replay:
        // It is, so far, not used, *and* we cannot guarantee
        // that they are sorted by stamp.
        // If we ever need the cache, without the order guarantee,
        // add a `register_send`, if `replay_mod()`.
    }

    pub(crate) fn try_revisit(&mut self) -> bool {
        if self.threshold.is_some()
            || self.threshold_cancel.as_ref().is_some_and(|c| c.threshold().is_some())
        {
            return false;
        }
        loop {
            // `P4-GATED` G1: a gate report or abort at `RevisitApply` must end
            // the run here — `complete_execution`'s own stop test has already
            // passed, and its `!more` branch would record exhaustion.
            if self.conf_stop_requested() && self.conf_stops_revisits() {
                self.conf_record_end(crate::conformance::report::SearchEnd::StoppedAtFirstReport);
                return false;
            }
            debug!(
                "Finished execution with current rqueue {:?}",
                self.current.rqueue.clone()
            );
            if self.current.rqueue.is_empty() {
                if self.try_pop_state() {
                    continue;
                }
                return false;
            }
            let rev = {
                pop_worklist(
                    &mut self.current.rqueue,
                    self.config.schedule_policy == SchedulePolicy::Arbitrary,
                    &mut self.rng,
                )
            };
            if self.config.verbose >= 3 {
                println!("Revisit {} <= {}", rev.pos(), rev.rev());
            }
            // Execute first feasible revisit; if skipped, continue polling worklist.
            if match &rev {
                RevisitEnum::ForwardRevisit(r) => self.forward_revisit(r),
                RevisitEnum::BackwardRevisit(r) => self.backward_revisit(r),
            } {
                if self.conf_revisit_gate(&rev) {
                    // Pruned before it ever ran: poll the worklist for the
                    // next alternative rather than launching this one.
                    continue;
                }
                return true;
            }
        }
    }

    /// §4.1's revisit-apply gate, plus §9's backstop assertion.
    ///
    /// Runs after the pop has mutated or installed the graph and **before**
    /// the re-execution is launched, so the gate sees precisely the graph the
    /// draft reports on (`SetRF(G|_{E∖D}, r, e)`) and a doomed re-execution is
    /// skipped entirely rather than explored and then cut.
    ///
    /// **The label kind discriminates, and it does two jobs.** An rf re-point
    /// or a backward install is a `Step` on the revisited graph and is gated.
    /// A CToss/Choice flip is not: the draft's `SetND` is ungated, recursing
    /// into `Visit` directly.
    ///
    /// The third arm is §9's second run-time layer — "the revisit-apply site's
    /// label-kind discrimination (§4.1) is a **backstop assertion only** (it
    /// can only ever see such a label if the primary guard already missed one;
    /// it fires as an internal invariant violation, not a user error)". An
    /// `Inbox` label here means a handler-entry guard did not fire, so this
    /// says *that*, rather than reporting a conformance verdict about a
    /// program conformance never had the right to explore.
    /// Returns whether the alternative was pruned and must not be run.
    ///
    /// **A prune here skips; it does not `block_exec` and `stop`.** §4.2's
    /// blanket wording says a prune records, blocks and stops, and that is
    /// right at the three gates that fire *inside* a running execution. This
    /// gate fires between executions, on a graph that has been prepared and
    /// not yet launched, and §4.1's own statement of purpose is that gating
    /// here "skips the doomed re-execution entirely". Blocking and stopping
    /// instead left `stop` set with nothing to clear it — `unstop` runs
    /// *before* `try_revisit` — so the next execution ran zero events and the
    /// completion gate then fired on a graph that was both pruned and
    /// unreplayed, which crashed in `wobs` on a blanked send value (the
    /// developer's F-A). **A departure from §4.2's uniform wording, recorded
    /// as one**, per criterion 13.
    ///
    /// **Why abandoning is safe — the derivation, not the conclusion**
    /// (gate-4 round 2, m6; the previous version asserted the conclusion in
    /// one sentence and the two premises it rests on were written nowhere).
    ///
    /// 1. `RQueue` is a `BTreeMap<usize, _>` and `pop_worklist` takes
    ///    `next_back()`, the **largest** stamp, so after a pop at `s₁` every
    ///    remaining entry has stamp `≤ s₁`.
    /// 2. **Stamps are globally unique within a graph** — one monotone
    ///    counter, `next_stamp`, applied once per label in `add`. A forward
    ///    revisit is keyed by the stamp of the *receive*; a backward one by
    ///    the stamp of the just-added *send*. So the two keys are never equal
    ///    and a backward pop following a skipped forward pop is at a strictly
    ///    smaller stamp `s₂ < s₁`.
    /// 3. **Lossy sends are out of scope (§9)**, so `lossy_budget == 0` and a
    ///    gated forward revisit is always at a `RecvMsg` — the `SendMsg` arm
    ///    of `forward_revisit` is reachable only through the lossy path.
    ///    After `cut_to_stamp(s₁)` that receive is the last label of its
    ///    thread, and a `RecvMsg` is the source of no rf, `TCreate` or `TEnd`
    ///    edge, so it has **no outgoing porf edge at all**.
    /// 4. `revisit_view` is `view_from_stamp(stamp(rev.pos)) ∪ porf(send) ∪
    ///    {Begin}`. The first component excludes the mutated event by (2),
    ///    the second by (3), the third adds only index-0 labels. **So a
    ///    skipped forward revisit's in-place mutation can never be copied
    ///    into a later backward revisit's view.**
    /// 5. A skipped *backward* revisit is undone exactly: `push_state` takes
    ///    `current` wholesale, leaving `current.rqueue` empty, so the
    ///    `continue` below falls into `try_pop_state` and restores graph and
    ///    queue together.
    ///
    /// **Premise (3) is the fragile one.** If §9 ever admits lossy sends, the
    /// mutated event can be a `SendMsg`, which *does* have an outgoing rf
    /// edge, and step (4) fails. Recorded as obligation **O-skip** in
    /// `backlog/algorithm-issues.md` so it has a name to be found by.
    fn conf_revisit_gate(&mut self, rev: &RevisitEnum) -> bool {
        if self.threshold_stop().is_some() {
            return false;
        }
        // `MIN-ENGINES` E2-1: the revisit-apply gate returns at entry in the
        // three plain-scheduled modes — before the label match (and the §9
        // backstop in it), the box take and the carry clone.
        let Some(ctx) = self.conf.as_ref() else {
            return false;
        };
        if ctx.mode().plain_scheduling() {
            return false;
        }
        let pos = rev.pos();
        match self.current.graph.label(pos) {
            // Not gated: the draft's `SetND`.
            LabelEnum::CToss(_) | LabelEnum::Choice(_) => {}
            // Gated: an rf re-point or a backward install.
            LabelEnum::RecvMsg(_) | LabelEnum::SendMsg(_) | LabelEnum::Block(_) => {
                let Some(mut ctx) = self.conf.take() else {
                    return false;
                };
                #[cfg(test)]
                gate_takes_bump();
                // `P4-GATED` G1: the gate sink needs the popped position, the
                // revisit kind, the new source and, for a backward pop, the
                // outgoing state's carried pair (the state `backward_revisit`
                // just pushed).
                let source = match rev.rev() {
                    RevisitPlacement::Default(s) => Some(*s),
                    RevisitPlacement::Inbox(_) => None,
                };
                let site = match rev {
                    RevisitEnum::ForwardRevisit(_) => crate::conformance::ctx::GateAt {
                        at: pos,
                        revisit: Some(crate::conformance::ctx::RevisitKind::Forward),
                        source,
                        outgoing_carry: None,
                    },
                    RevisitEnum::BackwardRevisit(_) => crate::conformance::ctx::GateAt {
                        at: pos,
                        revisit: Some(crate::conformance::ctx::RevisitKind::Backward),
                        source,
                        outgoing_carry: self.states.last().map(|st| {
                            #[cfg(test)]
                            carry_clones_bump();
                            st.conf_carry.borrow().clone()
                        }),
                    },
                };
                let outcome = ctx.gate_at(
                    crate::conformance::ctx::Gate::RevisitApply,
                    Some(site),
                    &self.current.graph,
                    &self.current,
                );
                if outcome == crate::conformance::ctx::GateOutcome::Prune {
                    ctx.abandon_revisit();
                }
                if let crate::conformance::report::SearchEnd::Threshold(reason) = ctx.end() {
                    self.threshold = Some(reason);
                    self.stop();
                    if let Some(cancel) = &self.threshold_cancel {
                        cancel.stop_threshold(self.threshold.clone().unwrap());
                    }
                }
                self.conf = Some(ctx);
                return outcome == crate::conformance::ctx::GateOutcome::Prune;
            }
            lab => panic!(
                "conformance: internal invariant violation — a revisit at {pos} \
                 carries the label `{lab}`, which conformance's handler-entry \
                 guards (conf-plan.md §9) should have rejected before it could \
                 be installed. This is a backstop, not a user error."
            ),
        }
        false
    }

    fn forward_revisit(&mut self, rev: &Revisit) -> bool {
        let placement = self.fmt_revisit_placement(&rev.rev);
        info!("[revisit/forward] start {} <= {}", rev.pos, placement);
        let pos = rev.pos;
        let stamp = self.current.graph.label(pos).stamp();

        if matches!(self.current.graph.label(pos), LabelEnum::Inbox(_)) {
            if let RevisitPlacement::Inbox(sends) = &rev.rev {
                // For inbox forward revisits, validate the chosen subset in the
                // prefix first; if invalid, skip before mutating the current graph.
                let view = self.current.graph.view_from_stamp(stamp);
                let prefix = self.current.graph.copy_to_view(&view);
                let Some(inbox) = prefix.inbox_label(pos) else {
                    return false;
                };
                if !self
                    .checker
                    .is_revisit_consistent_inbox(&prefix, inbox, sends)
                {
                    info!(
                        "  [revisit] skip inbox {} due to inconsistent subset {}",
                        pos,
                        self.fmt_event_set(sends)
                    );
                    return false;
                }
            }
        }

        let lab = self.current.graph.label_mut(pos);

        match lab {
            LabelEnum::CToss(ctlab) => ctlab.set_result(!ctlab.result()),
            LabelEnum::Choice(chlab) => {
                let result = chlab.result();
                let end = *chlab.range().end();
                chlab.set_result(result + 1);

                if result + 1 < end {
                    // we have not reached the end yet, so set another revisit
                    push_worklist(
                        &mut self.current.rqueue,
                        stamp,
                        RevisitEnum::new_forward(pos, Event::new_init()),
                    );
                }
            }
            LabelEnum::Sample(sample) => {
                let more = sample.next();
                if more {
                    // we have not reached the end yet, so set another revisit
                    push_worklist(
                        &mut self.current.rqueue,
                        stamp,
                        RevisitEnum::new_forward(pos, Event::new_init()),
                    );
                }
            }
            LabelEnum::RecvMsg(_rlab) => self.change_rf(rev),
            // Inbox revisits also go through change_rf, but replace a full send set.
            LabelEnum::Inbox(_ilab) => self.change_rf(rev),
            LabelEnum::SendMsg(slab) => {
                slab.set_dropped();
                self.current.graph.incr_dropped_sends();
            }
            #[cfg(feature = "symbolic")]
            LabelEnum::ConstraintEval(c) => {
                c.set_branch_taken(!c.branch_taken());
            }
            _ => panic!(),
        };
        self.current.graph.cut_to_stamp(stamp);
        debug!("After cut");
        debug!("{}", self.print_graph(None));
        true
    }

    // Mark events in the porf-prefix as non revisitable
    fn mark_prefix_non_revisitable(&mut self, revisit_placement: RevisitPlacement) {
        let mut prefix = VectorClock::new();
        match revisit_placement {
            RevisitPlacement::Default(send) => {
                prefix.update(self.current.graph.send_label(send).unwrap().porf());
            }
            RevisitPlacement::Inbox(sends) => {
                // Inbox revisit prefix is the union of porf-prefixes of all chosen sends.
                for s in sends {
                    prefix.update(self.current.graph.send_label(s).unwrap().porf());
                }
            }
        }

        for thread in self.current.graph.threads.iter_mut() {
            let j = thread
                .labels
                .partition_point(|lab| prefix.contains(lab.pos()));
            for lab in &mut thread.labels[..j] {
                match lab {
                    LabelEnum::RecvMsg(rlab) => rlab.set_revisitable(false),
                    LabelEnum::Inbox(ilab) => ilab.set_revisitable(false),
                    _ => {}
                };
            }
        }
    }

    fn backward_revisit(&mut self, rev: &Revisit) -> bool {
        info!(
            "================ begin backward_revisit for {:?} ===================",
            rev
        );
        let v = self.current.graph.revisit_view(rev);
        let mut ng = self.current.graph.copy_to_view(&v);
        // If any send's reader was set to the revisited receive via
        // cancelled_recv_readers fallback, update it before change_rf.
        ng.pop_fallback_readers(rev.pos);
        // Save current state so alternative pending revisits remain explorable.
        self.push_state();
        self.current.graph = ng;

        self.mark_prefix_non_revisitable(rev.rev.clone());

        // println!("After marking prefix");

        self.change_rf(rev);

        // println!("After change rf");

        if self.config.verbose >= 3 {
            println!("After backward revisit graph");
            println!("{}", self.current.graph);
        }

        if let Some(pqueue_pair) = &self.pqueue {
            let mut queue = pqueue_pair
                .0
                .lock()
                .expect("Couldn't lock shared work queue");

            if queue.len() < ExecutionPool::MAX_QUEUE_SIZE {
                // Push this revisit onto the parallel revisit queue
                // and return false. This signals to the caller that this
                // worker can continue working on other local executions
                // that are available.
                queue.push_back(Some(self.current.graph.clone()));
                pqueue_pair.1.notify_one();
                return false;
            }
        }

        true
    }

    fn pick_ctoss(&mut self, pos: Event) -> bool {
        self.telemetry.histogram(EXECS_EST.to_owned(), 2.0);

        let toss = rand::rng().random_range(0..=1) == 0;
        cast!(self.current.graph.label_mut(pos), LabelEnum::CToss).set_result(toss);
        toss
    }

    fn pick_choice(&mut self, pos: Event) -> usize {
        let choice = cast!(self.current.graph.label_mut(pos), LabelEnum::Choice);
        let range = choice.range();
        let start = *range.start();
        let end = *range.end();
        let rand_value = rand::rng().random_range(start..=end);
        choice.set_result(rand_value);

        self.telemetry
            .histogram(EXECS_EST.to_owned(), (end - start + 1) as f64);
        rand_value
    }

    /// Change an rf according to the revisit
    fn change_rf(&mut self, rev: &Revisit) {
        self.current.graph.change_rf_placement(rev.pos, &rev.rev);
    }

    fn pick_revisit(&mut self, revs: Vec<Event>, pos: Event) {
        self.telemetry
            .histogram(EXECS_EST.to_owned(), (revs.len() + 1) as f64);

        let idx = rand::rng().random_range(0..=revs.len());
        if idx < revs.len() {
            push_worklist(
                &mut self.current.rqueue,
                self.current.graph.label(pos).stamp(),
                RevisitEnum::new_backward(revs[idx], pos),
            );
            // Note: this code adds a Block with BlockType::Assume to the current execution.
            // This makes it seem like the Must model had "assume(false)" when in fact it does not.
            // This behavior only happens during Must `estimate` mode, where a random number is used
            // to pick some other revisit to execute instead of the current execution to simulate
            // the case that one of the other random revisits was chosen instead.

            // Using `BlockType::Assume` is an implementation detail which can leak out to the customer
            // in a couple ways--if they print out the execution graph they can see it, and if they
            // use a monitor, the monitor's EndCondition will be EndCondition::AssumeFailed.
            self.block_exec(BlockType::Assume); // Block this and revisit something else.
            self.stop();
        }
    }

    fn try_pop_state(&mut self) -> bool {
        if self.states.is_empty() {
            return false;
        }
        let state = self.states.pop().unwrap();
        self.current = state;
        true
    }

    fn push_state(&mut self) {
        self.states.push(std::mem::take(&mut self.current));
    }

    fn is_replay(&self, pos: Event) -> bool {
        self.current.graph.contains(pos)
    }

    fn warn(&mut self, msg: &str) {
        eprintln!("{}", msg);
        self.warn_limit -= 1;
        if self.config.warnings_as_errors {
            eprintln!("Exiting process because warnings_as_errors is set");
            std::process::exit(exitcode::DATAERR);
        }
    }

    pub(crate) fn threshold_stop(&self) -> Option<crate::ThresholdStop> {
        self.threshold.clone().or_else(|| {
            self.threshold_cancel.as_ref().and_then(|c| c.threshold())
        })
    }

    pub(crate) fn stats(&self) -> Stats {
        Stats {
            threshold: self.threshold_stop(),
            execs: self.telemetry.read_counter(EXECS.into()).unwrap_or(0) as usize,
            block: self.telemetry.read_counter(BLOCKED.into()).unwrap_or(0) as usize,
            assertions: self.telemetry.read_counter(ASSERTS.into()).unwrap_or(0) as usize,
            coverage: self.telemetry.coverage.export_aggregate().into(),
            max_graph_events: self.max_graph_events,
        }
    }

    pub(crate) fn execs_est(&self) -> f64 {
        self.telemetry
            .read_histogram(EXECS_EST.into())
            .unwrap_or(0.0)
    }

    pub(crate) fn config(&self) -> &Config {
        &self.config
    }

    pub(crate) fn monitors(&mut self) -> &mut BTreeMap<ThreadId, MonitorInfo> {
        &mut self.monitors
    }

    /// Prints the trace in Turmoil format
    pub(crate) fn print_turmoil_trace(&self) {
        if self.config.turmoil_trace_file.is_some() {
            let trace = self.current.graph.top_sort(None);

            let serialized_trace = trace.filter();
            let serialized_trace_str = serde_json::to_string(&serialized_trace).unwrap();

            let mut out_file = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(self.config.turmoil_trace_file.as_ref().unwrap())
                .unwrap();

            std::io::Write::write(
                &mut out_file,
                format!("{}\n", serialized_trace_str).as_bytes(),
            )
            .unwrap();
        }
    }

    pub(crate) fn print_graph(&self, pos: Option<Event>) -> String {
        let out = if self.config.pretty_graph_printing {
            format!("{}", self.current.graph.pretty_display())
        } else {
            format!("{}", self.current.graph)
        };
        if self.config.dot_file.is_some() {
            self.print_graph_dot(pos)
                .expect("could not dot-print to supplied file");
        }
        if self.config.trace_file.is_some() {
            self.print_graph_trace(pos)
                .expect("could not print trace to supplied file");
        }

        out
    }

    fn print_graph_dot(&self, error: Option<Event>) -> std::io::Result<()> {
        let v = if let Some(event) = error {
            self.current.graph.porf(event)
        } else {
            self.current
                .graph
                .view_from_stamp(self.current.graph.stamp())
        };
        let num_execs = self.telemetry.read_counter(EXECS.to_owned()).unwrap_or(0);
        let create_file = error.is_some() || num_execs == 1;
        let mut out_file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(create_file)
            .write(true)
            //.append(!create_file)
            .append(false)
            .open(self.config.dot_file.as_ref().unwrap())
            .unwrap();

        std::io::Write::write(
            &mut out_file,
            "strict digraph {\n\
            node [shape=plaintext]\n\
            labeljust=l\n\
            splines=false\n"
                .to_string()
                .as_bytes(),
        )?;

        let g = &self.current.graph;
        for (tid, ind) in v.entries() {
            std::io::Write::write(
                &mut out_file,
                format!("subgraph cluster_{} {{\n", tid).as_bytes(),
            )?;
            std::io::Write::write(
                &mut out_file,
                format!("\tlabel=\"thread {}\"\n", tid).as_bytes(),
            )?;
            for j in 1..ind {
                let pos = Event::new(tid, j);
                let is_error = error.is_some() && error.unwrap() == pos;
                std::io::Write::write(
                    &mut out_file,
                    format!(
                        "\t\"{}\" [label=<{}>{}]\n",
                        pos,
                        g.label(pos),
                        if is_error {
                            ",style=filled,fillcollor=yellow"
                        } else {
                            ""
                        }
                    )
                    .as_bytes(),
                )?;
            }
            std::io::Write::write(&mut out_file, "}\n".to_string().as_bytes())?;
        }

        for (tid, ind) in v.entries() {
            for j in 1..ind + 1 {
                let pos = Event::new(tid, j);
                if j < ind {
                    // last event for this thread
                    std::io::Write::write(
                        &mut out_file,
                        format!("\"{}\" -> \"{}\"\n", pos, pos.next()).as_bytes(),
                    )?;
                }
                if g.is_recv(pos) {
                    let rlab = g.recv_label(pos).unwrap();
                    if rlab.rf().is_some() {
                        std::io::Write::write(
                            &mut out_file,
                            format!("\"{}\" -> \"{}\"[color=green]\n", rlab.rf().unwrap(), pos)
                                .as_bytes(),
                        )?;
                    }
                }
            }
        }

        std::io::Write::write(&mut out_file, "}\n".to_string().as_bytes())?;
        Ok(())
    }

    fn print_graph_trace(&self, error: Option<Event>) -> std::io::Result<()> {
        let g = &self.current.graph;

        let maxs = if let Some(e) = error {
            vec![e]
        } else {
            g.thread_ids()
                .iter()
                .filter(|&&tid| {
                    let last = g.thread_last(tid).unwrap().pos();
                    !g.is_send(last) || g.is_rf_maximal_send(last)
                })
                .map(|&tid| g.thread_last(tid).unwrap().pos())
                .collect()
        };

        let num_execs = self.telemetry.read_counter(EXECS.to_owned()).unwrap_or(0);
        let create_file = error.is_some() || num_execs == 1;
        let mut out_file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(create_file)
            .write(true)
            .append(!create_file)
            .open(self.config.trace_file.as_ref().unwrap())
            .unwrap();

        let mut v = VectorClock::new();
        for e in maxs {
            self.print_graph_trace_util(&mut out_file, &mut v, e)?
        }
        std::io::Write::write(&mut out_file, "\n".to_string().as_bytes())?;
        Ok(())
    }

    fn print_graph_trace_util(
        &self,
        file: &mut std::fs::File,
        view: &mut VectorClock,
        e: Event,
    ) -> std::io::Result<()> {
        let g = &self.current.graph;

        if view.contains(e) {
            return Ok(());
        }

        let start_idx = view.get(e.thread).unwrap_or(0);

        view.update_or_set(e);
        for i in start_idx..=e.index {
            let ei = Event::new(e.thread, i);
            if g.is_recv(ei) && g.recv_label(ei).unwrap().rf().is_some() {
                self.print_graph_trace_util(file, view, g.recv_label(ei).unwrap().rf().unwrap())?;
            }
            if g.is_inbox(ei) {
                if let Some(rfs) = g.inbox_label(ei).unwrap().rfs() {
                    for rf in rfs {
                        self.print_graph_trace_util(file, view, rf)?;
                    }
                }
            }
            if let LabelEnum::TJoin(jlab) = g.label(ei) {
                self.print_graph_trace_util(file, view, g.thread_last(jlab.cid()).unwrap().pos())?;
            }
            if let LabelEnum::Begin(blab) = g.label(ei) {
                if blab.parent().is_some() {
                    self.print_graph_trace_util(file, view, blab.parent().unwrap())?;
                }
            }
            std::io::Write::write(file, format!("{}\n", g.label(ei),).as_bytes())?;
        }
        Ok(())
    }

    /// Enforce that monitors are only spawned from the main thread
    /// at the very start of the execution.
    pub(crate) fn validate_monitor_spawn(&self, curr: &Event) {
        // Check for simplicity (optional)
        if curr.thread != main_thread_id() {
            panic!("Monitors can only be spawned from the main thread");
        }
        let g = &self.current.graph;
        for i in 1..curr.index {
            let lab = g.create_label(Event::new(curr.thread, i));
            if lab.is_none() || !self.monitors.contains_key(&lab.unwrap().cid()) {
                panic!("Monitors must be spawned before any other instruction");
            }
        }
    }
    pub(crate) fn unstuck_joiners(state: &mut ExecutionState, finished: ThreadId) {
        let must = state.must.borrow();
        for task in state.tasks.iter_mut() {
            if !task.is_stuck() {
                continue;
            }
            // A task with TaskState::Blocked that is waiting for a Join
            // must have the Join label in the graph, *but* the instruction
            // pointer is one instruction behind.
            // Detect this, ensure it's waiting for the finished tid, and unblock it
            let tid = must.to_thread_id(task.id());
            let curr = Event::new(tid, task.instructions as u32);
            if let LabelEnum::TJoin(jlab) = must.current.graph.label(curr.next()) {
                if jlab.cid() == finished {
                    task.unstuck();
                }
            }
        }
    }

    fn fmt_revisit_item(&self, rev: &RevisitEnum) -> String {
        match rev {
            RevisitEnum::ForwardRevisit(r) => {
                format!(
                    "forward {} <= {}",
                    r.pos,
                    self.fmt_revisit_placement(&r.rev)
                )
            }
            RevisitEnum::BackwardRevisit(r) => {
                format!(
                    "backward {} <= {}",
                    r.pos,
                    self.fmt_revisit_placement(&r.rev)
                )
            }
        }
    }

    fn fmt_events(&self, events: &[Event]) -> String {
        events
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn fmt_event_set(&self, events: &[Event]) -> String {
        format!("{{{}}}", self.fmt_events(events))
    }

    fn fmt_revisit_placement(&self, placement: &RevisitPlacement) -> String {
        match placement {
            RevisitPlacement::Default(ev) => ev.to_string(),
            RevisitPlacement::Inbox(v) => self.fmt_event_set(v),
        }
    }
}

fn push_worklist(worklist: &mut RQueue, stamp: usize, r: RevisitEnum) {
    if worklist.get(&stamp).is_none() {
        worklist.insert(stamp, Vec::new());
    }
    let alts = worklist.get_mut(&stamp).unwrap();
    alts.push(r);
}

fn pop_worklist(worklist: &mut RQueue, is_arbitrary: bool, rng: &mut Pcg64Mcg) -> RevisitEnum {
    let (stamp, rev, is_empty) = {
        let (stamp, revs) = worklist
            .iter_mut()
            .next_back()
            .expect("worklist is not empty");
        if !is_arbitrary {
            let rev = revs.pop().unwrap();
            (*stamp, rev, revs.is_empty())
        } else {
            // Choose randomly from alternatives at the highest stamp
            let idx = rng.random_range(0..revs.len());
            let rev = revs.swap_remove(idx);
            (*stamp, rev, revs.is_empty())
        }
    };
    if is_empty {
        worklist.remove(&stamp);
    }
    rev
}

fn compute_inbox_possible_subsets_from_rfs(
    events: &[Event],
    min: usize,
    max: Option<usize>,
    must_include: Option<Event>,
) -> Vec<Vec<Event>> {
    fn build(
        idx: usize,
        events: &[Event],
        min: usize,
        max_len: usize,
        must_include: Option<Event>,
        has_must: bool,
        current: &mut Vec<Event>,
        out: &mut Vec<Vec<Event>>,
    ) {
        if current.len() > max_len {
            return;
        }
        let remaining = events.len() - idx;
        if current.len() + remaining < min {
            return;
        }

        if idx == events.len() {
            let len = current.len();
            if len >= min && len <= max_len && must_include.is_none_or(|_| has_must) {
                out.push(current.clone());
            }
            return;
        }

        // Exclude current event
        build(
            idx + 1,
            events,
            min,
            max_len,
            must_include,
            has_must,
            current,
            out,
        );

        // Include current event
        current.push(events[idx]);
        build(
            idx + 1,
            events,
            min,
            max_len,
            must_include,
            has_must || must_include == Some(events[idx]),
            current,
            out,
        );
        current.pop();
    }

    let max_len = max.map_or(events.len(), |m| m.min(events.len()));
    if min > max_len || must_include.is_some_and(|event| !events.contains(&event)) {
        return Vec::new();
    }

    let mut subsets: Vec<Vec<Event>> = Vec::new();
    build(
        0,
        events,
        min,
        max_len,
        must_include,
        false,
        &mut Vec::new(),
        &mut subsets,
    );
    subsets
}

#[cfg(test)]
mod tests {
    use REPLAY::{ReplayInformation, TopologicallySortedExecutionGraph};

    use super::*;

    use crate::{
        event::Event,
        loc::{CommunicationModel, SendLoc},
        thread::construct_thread_id,
        Config, LabelEnum,
    };

    fn setup_must_for_replay() -> Must {
        let main_tid = construct_thread_id(0);
        let config = Config::default();
        let mut must = Must::new(config.clone(), true);
        let mut tseg = TopologicallySortedExecutionGraph::new();
        let send_at_0 = LabelEnum::SendMsg(SendMsg::new(
            Event::new(main_tid, 0),
            SendLoc::new_empty(main_tid),
            CommunicationModel::default(),
            Val::new("bob"),
            MonitorSends::new(),
            false,
        ));
        tseg.insert_label(send_at_0.clone());
        let error_state = MustState::new();
        must.replay_info = ReplayInformation::create(tseg, error_state, config.clone());
        must.replay_info.next_task(); // Advance to (t0, 0)
        must
    }

    #[test]
    #[should_panic(expected = "Executing (t0, 1) instead of the counterexample's (t0, 0)")]
    fn test_try_consume_panic_on_index_mismatch() {
        let mut must = setup_must_for_replay();

        let tid = construct_thread_id(0);
        let send_at_1 = LabelEnum::SendMsg(SendMsg::new(
            Event::new(tid, 1),
            SendLoc::new_empty(tid),
            CommunicationModel::default(),
            Val::new("bob"),
            MonitorSends::new(),
            false,
        ));

        // Try to replay with the wrong thread.
        must.try_consume(&send_at_1);
    }
}

#[cfg(test)]
mod threshold_tests {
    use super::*;

    #[test]
    fn el_budget_child() {
        if std::env::var_os("EL_BUDGET").is_none() { return; }
        let must = Rc::new(RefCell::new(Must::new(
            Config::builder().with_thread_threshold(2).with_dump_large_graph(true).build(),
            false,
        )));
        let program = Arc::new(|| {
            for _ in 0..10 { let _: bool = crate::nondet(); }
        });
        for _ in 0..2 {
            crate::explore(&must, &program);
            assert!(must.borrow().stats().threshold.is_some());
            assert_eq!(must.borrow().warn_limit, 0);
            must.borrow_mut().reset_for_reuse();
        }
    }

    #[test]
    fn et_warning_budget_does_not_disable_threshold() {
        let must = Rc::new(RefCell::new(Must::new(
            Config::builder().with_thread_threshold(2).build(), false,
        )));
        let program = Arc::new(|| {
            let (tx, _rx) = crate::channel::Builder::<i32>::new().build();
            for i in 0..10 { tx.send_msg(i); }
        });
        for _ in 0..2 {
            must.borrow_mut().warn_limit = 0;
            crate::explore(&must, &program);
            let stats = must.borrow().stats();
            assert_eq!((stats.execs, stats.block), (0, 0));
            assert_eq!(stats.threshold.unwrap().limit, 2);
            must.borrow_mut().reset_for_reuse();
        }
    }
}

#[cfg(test)]
mod budget_tests;

#[cfg(test)]
mod handout_tests;
