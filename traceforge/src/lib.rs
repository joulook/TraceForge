// #![doc = include_str!("../../README.md")]
// Lets `#[derive(SummaryShape)]`'s `::traceforge::…` paths resolve inside this crate.
extern crate self as traceforge;
pub mod channel;
// §3 item 4's re-export, which S4 deferred because every item in the module
// was `pub(crate)` and publishing then would have exported an empty namespace
// while committing an unstable surface to semver. S5 lands it: see
// `conformance`'s own "public surface" note for what is exported and why that
// set.
pub mod conformance;
pub mod program;
mod cons;
pub mod coverage;
pub use coverage::{CoverageInfo, ExecutionId};
pub mod parallel_verify;
pub use parallel_verify::verify_partitioned_rayon;

mod event;
mod event_label;
mod exec_graph;
mod exec_pool;
pub mod future;
// pub mod turmoil; // working on tcp support
// mod experimental_runtimes;
mod identifier;
mod indexed_map;
pub mod loc;
pub mod monitor_types;
pub mod msg;
mod must;

#[cfg(test)]
mod progress_tests;
#[cfg(test)]
mod progress_tester_tests;
#[cfg(test)]
mod largeprint_tests;
#[cfg(test)]
mod largeprint_tester_tests;
mod predicate;
mod replay;
mod revisit;
mod runtime;
pub mod sync;
mod telemetry;
mod testmode;
use future::spawn_receive;
pub use testmode::{parallel_test, test};

#[cfg(feature = "symbolic")]
pub mod symbolic;
pub mod thread;
mod vector_clock;

pub use crate::msg::Val;
/// Per-operation visibility for conformance checking (mixed visibility).
pub use event_label::Visibility;
// `Val` is used by monitors.

use channel::{cons_to_model, self_loc_comm, thread_loc_comm, Receiver};
use coverage::ExecutionObserver;
use event_label::{Annotation, Block, BlockType, CToss, Choice, RecvMsg, SendMsg};
use loc::{CommunicationModel, Loc, RecvLoc, SendLoc};
use msg::Message;

use rand::{distr::Distribution, Rng};
use replay::ReplayInformation;
use runtime::execution::{Execution, ExecutionState};
use runtime::failure::persist_task_failure;
use runtime::thread::continuation::{ContinuationPool, CONTINUATION_POOL};
use runtime::thread::switch;

use log::{debug, info, trace};
use serde::{Deserialize, Serialize};
use smallvec::alloc::sync::Arc;
use std::cell::RefCell;
use std::collections::HashMap;
use std::future::Future;
use std::io::Write;
use std::iter;
use std::rc::Rc;
use std::time::Instant;
use thread::{spawn_without_switch, JoinHandle, ThreadId};

use crate::event_label::*;
use crate::exec_pool::ExecutionPool;
use crate::must::{MonitorInfo, Must};
use crate::predicate::{normalize_vec_tag, PredicateType};

use std::any::type_name;

fn type_of<T>(_: &T) -> &'static str {
    type_name::<T>()
}

// Each stream keeps its last print for the entire process, across runs and workers.
static PROGRESS: std::sync::Mutex<[Option<std::time::Duration>; 2]> =
    std::sync::Mutex::new([None, None]);

#[cfg(test)]
static PROGRESS_CLOCK: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(u64::MAX);
#[cfg(test)]
static PROGRESS_CLOCK_STEP: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

fn progress_now() -> std::time::Duration {
    #[cfg(test)]
    {
        use std::sync::atomic::Ordering::SeqCst;
        let now = PROGRESS_CLOCK.load(SeqCst);
        if now != u64::MAX {
            if PROGRESS_CLOCK_STEP.load(SeqCst) {
                PROGRESS_CLOCK.fetch_add(1_000, SeqCst);
            }
            return std::time::Duration::from_millis(now);
        }
    }
    static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    START.get_or_init(Instant::now).elapsed()
}

/// `--quiet` (export, online): no per-task, per-execution or unwind line is printed; the final
/// statistics and the measurements block are unchanged; for stderr see [`quiet_stderr`].
/// Process-wide, set once before the run.
static QUIET: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub(crate) fn set_quiet() {
    QUIET.store(true, std::sync::atomic::Ordering::Relaxed);
    // The unwind of a dropped execution's coroutine (the generator crate's `Cancel` payload) is
    // not printed. Installed here, before the run, so it filters every path, including those that
    // never install the replay hook (`runtime::failure`), which wraps this one when it does.
    // While `QuietStderr` holds the exploration's stderr, any other panic is written to the
    // saved descriptor.
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let cancel = matches!(
            info.payload().downcast_ref::<generator::Error>(),
            Some(generator::Error::Cancel)
        );
        if cancel {
            return;
        }
        if !quiet_stderr::write_panic(info) {
            previous(info);
        }
    }));
}

pub(crate) fn quiet() -> bool {
    QUIET.load(std::sync::atomic::Ordering::Relaxed)
}

/// `--quiet`: the exploration's stderr goes to /dev/null. The generator crate's cancel (still
/// used when TraceForge's own cancel of a stopped task falls back to it, and by its `Drop`) swaps
/// the process-wide panic hook around the unwind (take, a silent hook, unwind, restore), so with
/// several threads cancelling, a `Cancel` unwind can run under std's default hook, which no hook
/// of ours can filter; it then writes to /dev/null. Written to the saved stderr: panics that reach
/// the hook installed by [`set_quiet`], and the parallel driver's report of a panicked task or
/// scope ([`report`]), which carries the panic's message. Not printed: a panic that runs under
/// the default hook while another thread cancels (its message is in that report when it ends the
/// task), and every other line the exploration writes to stderr (progress, the sequential
/// export's completions line).
pub(crate) mod quiet_stderr {
    use std::io::Write;
    use std::sync::Mutex;

    static SAVED: Mutex<Option<std::fs::File>> = Mutex::new(None);

    /// Holds fd 2 on /dev/null until dropped (a no-op unless `--quiet`, or off Unix).
    pub(crate) struct QuietStderr(bool);

    #[cfg(unix)]
    extern "C" {
        fn dup2(old: std::os::raw::c_int, new: std::os::raw::c_int) -> std::os::raw::c_int;
    }

    impl QuietStderr {
        pub(crate) fn begin() -> QuietStderr {
            #[cfg(unix)]
            if super::quiet() {
                use std::os::fd::{AsFd, AsRawFd};
                let saved = std::io::stderr().as_fd().try_clone_to_owned();
                let null = std::fs::OpenOptions::new().write(true).open("/dev/null");
                if let (Ok(saved), Ok(null)) = (saved, null) {
                    let _ = std::io::stderr().flush();
                    *SAVED.lock().unwrap_or_else(|e| e.into_inner()) = Some(saved.into());
                    // SAFETY: both descriptors are open; fd 2 becomes a copy of /dev/null.
                    if dup2_retry(null.as_raw_fd()) {
                        return QuietStderr(true);
                    }
                    *SAVED.lock().unwrap_or_else(|e| e.into_inner()) = None;
                }
            }
            QuietStderr(false)
        }
    }

    impl Drop for QuietStderr {
        fn drop(&mut self) {
            #[cfg(unix)]
            if self.0 {
                use std::os::fd::AsRawFd;
                let mut saved = SAVED.lock().unwrap_or_else(|e| e.into_inner());
                // `saved` is the stderr copied in `begin`; fd 2 gets it back. It is kept (and
                // reports still go to it) unless the restore succeeds.
                if saved.as_ref().is_some_and(|f| dup2_retry(f.as_raw_fd())) {
                    *saved = None;
                }
            }
        }
    }

    /// `dup2(old, 2)`, retried while interrupted; true when fd 2 is now a copy of `old`.
    #[cfg(unix)]
    fn dup2_retry(old: std::os::raw::c_int) -> bool {
        loop {
            // SAFETY: `old` is an open descriptor owned by the caller; only fd 2 is replaced.
            if unsafe { dup2(old, 2) } == 2 {
                return true;
            }
            if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
                return false;
            }
        }
    }

    /// Writes a line of the run's own failure report: to the saved stderr while `--quiet` holds
    /// fd 2 on /dev/null, else to stderr.
    /// A failed write is ignored (no panic: the quiet hook's `write_panic` takes the same lock).
    pub(crate) fn report(args: std::fmt::Arguments<'_>) {
        let mut saved = SAVED.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(file) = saved.as_mut() {
            let _ = writeln!(file, "{args}");
            return;
        }
        drop(saved);
        let _ = writeln!(std::io::stderr(), "{args}");
    }

    /// Writes a panic as std's default hook would, to the saved stderr; false when there is none.
    pub(crate) fn write_panic(info: &std::panic::PanicHookInfo<'_>) -> bool {
        let mut saved = SAVED.lock().unwrap_or_else(|e| e.into_inner());
        let Some(file) = saved.as_mut() else {
            return false;
        };
        let thread = std::thread::current();
        let name = thread.name().unwrap_or("<unnamed>");
        let payload = info
            .payload()
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| info.payload().downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "Box<dyn Any>".to_owned());
        let at = info.location().map(|l| l.to_string()).unwrap_or_default();
        let _ = writeln!(file, "thread '{name}' panicked at {at}:\n{payload}");
        true
    }
}

fn print_progress(text: &str, stderr: bool, flush: bool) {
    if quiet() {
        return;
    }
    let mut last = PROGRESS.lock().unwrap_or_else(|e| e.into_inner());
    let now = progress_now();
    let stream = usize::from(stderr);
    if last[stream].is_some_and(|t| now.saturating_sub(t).as_millis() < 1_000) {
        return;
    }
    // Hold the lock through printing, so admission and the actual write stay ordered.
    if stderr {
        eprintln!("{}", text);
        if flush {
            let _ = std::io::stderr().flush();
        }
    } else {
        println!("{}", text);
        if flush {
            let _ = std::io::stdout().flush();
        }
    }
    last[stream] = Some(now);
}

/// Filter pattern for thread names when computing filtered origination vectors.
/// Threads whose names contain this string will be excluded from the count.
pub const FILTERED_THREAD_NAME_PATTERN: &str = "traceforge";

/// The thread and configured limit that ended an exploration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdStop {
    pub thread: String,
    pub limit: u32,
}

impl std::fmt::Display for ThresholdStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "threshold: thread `{}` passed limit {}",
            self.thread.escape_debug(), self.limit)
    }
}

/// TraceForge exploration statistics.
#[derive(Default, Clone, Debug)]
pub struct Stats {
    /// Present when exploration stopped at the thread threshold.
    pub threshold: Option<ThresholdStop>,
    /// Number of complete executions explored
    pub execs: usize,
    /// Number of blocked executions explored
    pub block: usize,
    // Aggregate coverage information
    pub coverage: CoverageInfo,
    /// Maximum number of events across all execution graphs (complete or blocked)
    pub max_graph_events: usize,
    /// Executions whose failed assertions (`traceforge::assert`) are all in threads other than main;
    /// counted only under `--assertions-as-err` (P5 amendment 1, B9; printed by `count`).
    pub assertions: usize,
}

impl Stats {
    pub(crate) fn add(&mut self, rhs: &Stats) {
        if self.threshold.is_none() {
            self.threshold = rhs.threshold.clone();
        }
        self.execs += rhs.execs;
        self.block += rhs.block;
        self.assertions += rhs.assertions;
        self.coverage.merge(&rhs.coverage);
        if rhs.max_graph_events > self.max_graph_events {
            self.max_graph_events = rhs.max_graph_events;
        }
    }
}

/// Available scheduling policies for TraceForge.
///
/// These have no outcome on the number of executions
/// explored by TraceForge; they are mostly useful for debugging.
#[derive(PartialEq, Eq, Default, Clone, Copy, Serialize, Deserialize, Debug)]
pub enum SchedulePolicy {
    /// left-to-right (default)
    #[default]
    LTR,
    /// arbitrary
    Arbitrary,
}

/// Branching strategy for parallel verification.
///
/// Controls how work is partitioned when spawning parallel exploration tasks.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum BranchingStrategy {
    /// Uses rayon's built-in work-stealing instead of a manual shared queue.
    /// Surplus work items are spawned as rayon tasks via `scope.spawn()`.
    /// Each rayon thread reuses a thread-local Must instance.
    RevisitQueueRayon,
}

impl Default for BranchingStrategy {
    fn default() -> Self {
        BranchingStrategy::RevisitQueueRayon
    }
}

/// Available TraceForge modes. These are not set directly
/// by the user, but rather by the way TraceForge is called
/// (e.g., [`verify`] vs [`estimate`])
#[derive(PartialEq, Clone, Copy, Serialize, Deserialize, Debug)]
pub(crate) enum ExplorationMode {
    Verification,
    Estimation,
}

/// Available consistency models
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum ConsType {
    /// Totally-ordered coherence (deprecated)
    MO,
    /// Unordered channels
    Bag,
    /// Use FIFO instead.
    #[deprecated]
    WB,
    /// FIFO channels
    FIFO,
    /// Use Causal instead
    #[deprecated]
    CD,
    /// Causal Delivery
    Causal,
    /// Mailbox Delivery
    Mailbox,
}

/// Manually implement Serialize so that we can avoid the compile warning
/// caused by the macro expansion of #[derive(Serialize)] on deprecated
/// enum members.
impl Serialize for ConsType {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(match self {
            ConsType::MO => "MO",
            ConsType::Bag => "Bag",
            #[allow(deprecated)]
            ConsType::WB => "WB",
            ConsType::FIFO => "FIFO",
            #[allow(deprecated)]
            ConsType::CD => "CD",
            ConsType::Causal => "Causal",
            ConsType::Mailbox => "Mailbox",
        })
    }
}

/// Manually implement Deserialize so that we can avoid the compile
/// warning caused by the macro expansion of #[derive(Deserialize)]
/// on deprecated enum members.
impl<'de> Deserialize<'de> for ConsType {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        match s.as_str() {
            "MO" => Ok(ConsType::MO),
            "Bag" => Ok(ConsType::Bag),
            #[allow(deprecated)]
            "WB" => Ok(ConsType::WB),
            "FIFO" => Ok(ConsType::FIFO),
            #[allow(deprecated)]
            "CD" => Ok(ConsType::CD),
            "Causal" => Ok(ConsType::Causal),
            "Mailbox" => Ok(ConsType::Mailbox),
            _ => Err(serde::de::Error::custom(format!(
                "Invalid ConsType variant: {}",
                s
            ))),
        }
    }
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// TraceForge configuration options.
///
/// Use the [`ConfigBuilder`] class to construct a `Config` struct.
#[derive(Clone, Serialize, Deserialize)]
pub struct Config {
    #[serde(skip)]
    pub(crate) graph_audit: conformance::graph_audit::OptionalAudit,
    pub(crate) stack_size: usize,
    pub(crate) progress_report: usize,
    pub(crate) thread_threshold: u32,
    #[serde(default, skip_serializing_if = "is_false")]
    pub(crate) dump_large_graph: bool,
    /// P5 amendment 1 (B9), `--assertions-as-err`: the conformance exports and the online check
    /// summarise a failed `traceforge::assert` outside main (status `err`) and count the
    /// executions; `count` counts them. Off: every output as before (not serialized when off).
    #[serde(default, skip_serializing_if = "is_false")]
    pub(crate) assertions_as_err: bool,
    pub(crate) warnings_as_errors: bool,
    pub(crate) keep_going_after_error: bool,
    pub(crate) mode: ExplorationMode,
    pub(crate) cons_type: ConsType,
    pub(crate) schedule_policy: SchedulePolicy,
    /// The Must selector of a conformance run or a probe (`P4-SELECTOR` knob
    /// A); consulted only when `conf` or `probe` is set on the `Must`, so plain
    /// `verify` never reads it. `#[serde(default)]` so that a trace recorded
    /// before the field existed still loads.
    #[serde(default)]
    pub(crate) selector: conformance::Selector,
    pub(crate) max_iterations: Option<u64>,
    pub(crate) verbose: usize,
    pub(crate) seed: u64,
    pub(crate) symmetry: bool,
    pub(crate) vr: bool,
    pub(crate) lossy_budget: usize,
    pub(crate) dot_file: Option<String>,
    pub(crate) trace_file: Option<String>,
    pub(crate) error_trace_file: Option<String>,
    pub(crate) turmoil_trace_file: Option<String>,
    pub(crate) parallel: bool,
    pub(crate) parallel_workers: Option<usize>,
    pub(crate) partitioned_parallelization: bool,
    pub(crate) partitioned_num_threads: Option<usize>,
    pub(crate) partitioned_branching: BranchingStrategy,
    pub(crate) warmup: usize,
    pub(crate) iterations_until_split: usize,
    pub(crate) state_batch_size: usize,
    pub(crate) keep_per_execution_coverage: bool,
    pub(crate) predetermined_choices: HashMap<String, Vec<Vec<bool>>>,
    pub(crate) predetermined_global_choices: HashMap<String, bool>,
    pub(crate) pretty_graph_printing: bool,
    #[serde(skip)]
    pub(crate) callbacks: Arc<Mutex<Vec<Box<dyn ExecutionObserver + Send>>>>,

    #[cfg(feature = "symbolic")]
    pub(crate) symbolic: bool,
}

impl Config {
    pub fn builder() -> ConfigBuilder {
        ConfigBuilder::new()
    }

    pub(crate) fn rename_files(&mut self, suffix: String) {
        if let Some(dot) = &self.dot_file {
            self.dot_file = Some(dot.to_owned() + &suffix);
        }
        if let Some(trace) = &self.trace_file {
            self.trace_file = Some(trace.to_owned() + &suffix);
        }
        if let Some(turmoiltf) = &self.turmoil_trace_file {
            self.turmoil_trace_file = Some(turmoiltf.to_owned() + &suffix);
        }
    }
}

impl Default for Config {
    fn default() -> Self {
        ConfigBuilder::new().build()
    }
}

/// Builds a [`Config`] struct.
pub struct ConfigBuilder(Config);

impl Default for ConfigBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ConfigBuilder {
    pub fn new() -> Self {
        ConfigBuilder(Config {
            graph_audit: None,
            stack_size: 0x8000,
            progress_report: 0,
            thread_threshold: 1000,
            dump_large_graph: false,
            assertions_as_err: false,
            warnings_as_errors: false,
            keep_going_after_error: false,
            mode: ExplorationMode::Verification,
            cons_type: ConsType::FIFO,
            schedule_policy: SchedulePolicy::LTR,
            selector: conformance::Selector::Ltr,
            max_iterations: None,
            verbose: 0,
            seed: rand::rng().next_u64(),
            symmetry: false,
            vr: false,
            lossy_budget: 0,
            dot_file: None,
            trace_file: None,
            error_trace_file: None,
            turmoil_trace_file: None,
            parallel: false,
            parallel_workers: None,
            partitioned_parallelization: false,
            partitioned_num_threads: None,
            partitioned_branching: BranchingStrategy::default(),
            warmup: 100,
            iterations_until_split: 100,
            state_batch_size: 1,
            keep_per_execution_coverage: false,
            predetermined_choices: HashMap::new(),
            predetermined_global_choices: HashMap::new(),
            pretty_graph_printing: false,
            callbacks: Arc::new(Mutex::new(Vec::new())),
            #[cfg(feature = "symbolic")]
            symbolic: false,
        })
    }

    /// Checks whether the current config is valid and
    /// returns it if it is. Raises an error otherwise
    fn check_valid(self) -> Self {
        if self.0.symmetry {
            panic!("Symmetry reduction is currently not supported")
        }
        #[cfg(feature = "symbolic")]
        if self.0.symbolic && self.0.parallel {
            panic!("Symbolic/Condpor is not supported with parallel exploration yet");
        }
        if self.0.symmetry && self.0.schedule_policy == SchedulePolicy::Arbitrary {
            eprintln!("Symmetry reduction can only be used with LTR!");
            std::process::exit(exitcode::CONFIG);
        }
        if self.0.parallel && self.0.partitioned_parallelization {
            eprintln!("Cannot use both parallel and partitioned_parallelization modes!");
            std::process::exit(exitcode::CONFIG);
        }
        self
    }

    /// Determines TraceForge's running mode:
    /// Verification is for exhaustive exploration
    /// Estimation is for Monte Carlo estimation
    ///
    /// This is not something a user will set as a parameter.
    /// Instead, the mode is set by the top level routines `verify` or `estimate`
    #[allow(dead_code)]
    pub(crate) fn with_mode(mut self, m: ExplorationMode) -> Self {
        self.0.mode = m;
        self
    }

    /// Specifies the default stack size for user threads
    pub fn with_stack_size(mut self, s: usize) -> Self {
        self.0.stack_size = s;
        self
    }

    /// Selects a progress report after every `n` executions.
    /// Eligible lines print at most once per second per stream, shared by all
    /// reporters for the lifetime of the process.
    ///
    /// Note that if you do not specify this option, you will get the default behavior,
    /// an adaptive progress report that prints after 1, 2, 3, ..., 10, 20, 30, ... 100, 200, 300, etc.
    ///
    /// To completely disable progress output, use `with_progress_report(usize::MAX)`.
    pub fn with_progress_report(mut self, n: usize) -> Self {
        self.0.progress_report = n;
        self
    }

    /// Specifies the thread size above which TraceForge warns for infinite executions.
    /// That is, if a thread has more than `s` many events, a warning is printed on the console
    pub fn with_thread_threshold(mut self, s: u32) -> Self {
        self.0.thread_threshold = s;
        self
    }

    /// Print the graph when a thread exceeds the thread threshold. Off by default.
    pub fn with_dump_large_graph(mut self, b: bool) -> Self {
        self.0.dump_large_graph = b;
        self
    }

    /// Whether to treat warnings as actual errors
    pub fn with_warnings_as_errors(mut self, b: bool) -> Self {
        self.0.warnings_as_errors = b;
        self
    }

    /// Allow the exploration to continue even after an assertion violation
    /// has been discovered. Works only with `traceforge::assert`s since unlike `std::assert`,
    /// it does not panic
    pub fn with_keep_going_after_error(mut self, b: bool) -> Self {
        self.0.keep_going_after_error = b;
        self
    }

    /// Specifies the consistency model for TraceForge
    pub fn with_cons_type(mut self, t: ConsType) -> Self {
        self.0.cons_type = t;
        self
    }

    /// Specifies the scheduling policy for TraceForge
    pub fn with_policy(mut self, p: SchedulePolicy) -> Self {
        self.0.schedule_policy = p;
        self
    }

    /// Specifies an upper bound on the number of iterations
    pub fn with_max_iterations(mut self, n: u64) -> Self {
        self.0.max_iterations = Some(n);
        self
    }

    /// Controls how much input is printed in `stdout`
    /// 0 = default, sparse information
    /// 1 = more information, and print the execution graph every time it's blocked.
    /// 2 = even more information, and also print the graph of every execution, whether blocked or not.
    ///
    /// Note that you can **ALSO** get more information by increasing the log level
    /// by initializing the standard Rust logging.
    pub fn with_verbose(mut self, v: usize) -> Self {
        self.0.verbose = v;
        self
    }

    /// Seeds TraceForge's random number gneerator.
    /// Has no effect without `[SchedulePolicy::Random]`
    /// being the selected scheduling policy.
    pub fn with_seed(mut self, s: u64) -> Self {
        self.0.seed = s;
        self
    }

    /// Enables symmetry reduction
    pub fn with_symmetry(mut self, s: bool) -> Self {
        self.0.symmetry = s;
        self
    }

    /// Enables value reduction
    pub fn with_value(self, _s: bool) -> Self {
        panic!("Value reduction is currently not supported")
    }

    /// Consider executions where up to `budget` lossy messages are dropped.
    pub fn with_lossy(mut self, budget: usize) -> Self {
        self.0.lossy_budget = budget;
        self
    }

    /// Whenever the execution graph is printed, the same
    /// information will be written to this file in DOT format.
    ///
    /// Note that this is not printed when a counterexample is generated.
    ///
    /// See with_verbose() for more information
    pub fn with_dot_out(mut self, filename: &str) -> Self {
        self.0.dot_file = Some(filename.to_string());
        self
    }

    /// Whenever the execution graph is printed, the same
    /// information will be written to this file in text format.
    ///
    /// Note that this is not printed when a counterexample is generated.
    ///
    /// See with_verbose() for more information
    pub fn with_trace_out(mut self, filename: &str) -> Self {
        self.0.trace_file = Some(filename.to_string());
        self
    }

    /// Enables trace printing that can be read by turmoil in addition to console printing
    pub fn with_turmoil_trace_out(mut self, filename: &str) -> Self {
        self.0.turmoil_trace_file = Some(filename.to_string());
        self
    }

    /// If a counterexample is detected, a trace will be written to this file.
    /// This trace will allow you to replay the execution if you call
    /// replay(must_program, "/path/to/error/trace").
    /// "must_program" must be the same function/closure that generated
    /// the counterexample.
    pub fn with_error_trace(mut self, filename: &str) -> Self {
        self.0.error_trace_file = Some(filename.to_string());
        self
    }

    /// Enables parallel processing of model. By default the number of system
    /// cores is chosen as for the max worker count unless .with_parallel_workers()
    /// explicitly sets a value or env var MUST_PARALLEL_WORKERS is set.
    pub fn with_parallel(mut self, use_parallel: bool) -> Self {
        self.0.parallel = use_parallel;
        self
    }

    /// Sets the max number of parallel workers. None implies using using the
    /// number of available cores in the system unless overridden by env var
    /// MUST_PARALLEL_WORKERS. Requires that .with_parallel(true) is also set.
    pub fn with_parallel_workers(mut self, max_workers: usize) -> Self {
        self.0.parallel_workers = Some(max_workers);
        self
    }

    /// Enables partitioned parallelization using Rayon work-stealing.
    /// This is a different parallel strategy than .with_parallel() which uses a shared queue.
    /// Cannot be used together with .with_parallel(true).
    pub fn with_partitioned_parallelization(mut self, enabled: bool) -> Self {
        self.0.partitioned_parallelization = enabled;
        self
    }

    /// Sets the number of threads for partitioned parallelization.
    /// None (default) uses the number of logical CPUs.
    /// Requires .with_partitioned_parallelization(true).
    pub fn with_partitioned_num_threads(mut self, num_threads: usize) -> Self {
        self.0.partitioned_num_threads = Some(num_threads);
        self
    }

    /// Sets the branching strategy for partitioned parallelization.
    /// Default is BranchingStrategy::RevisitQueueRayon.
    /// Requires .with_partitioned_parallelization(true).
    pub fn with_partitioned_branching(mut self, branching: BranchingStrategy) -> Self {
        self.0.partitioned_branching = branching;
        self
    }

    /// Sets the number of executions the root worker runs in its initial
    /// exploration before the first split into parallel tasks. Default is 100.
    pub fn with_warmup(mut self, n: usize) -> Self {
        assert!(n > 0, "warmup must be > 0");
        self.0.warmup = n;
        self
    }

    /// Sets the number of executions each worker explores before splitting
    /// its saved states into new rayon tasks. Default is 100.
    pub fn with_iterations_until_split(mut self, n: usize) -> Self {
        assert!(n > 0, "iterations_until_split must be > 0");
        self.0.iterations_until_split = n;
        self
    }

    /// Number of (graph, rqueue) pairs per spawned task in `RevisitQueueRayon`.
    /// Default is 1. Higher values mean coarser tasks (less spawning overhead,
    /// but coarser load balancing).
    pub fn with_state_batch_size(mut self, batch_size: usize) -> Self {
        assert!(batch_size > 0, "state_batch_size must be > 0");
        self.0.state_batch_size = batch_size;
        self
    }

    /// Registers a callback that is called at the end of an execution by the model checker
    ///
    pub fn with_callback(self, cb: Box<dyn ExecutionObserver + Send>) -> Self {
        self.0
            .callbacks
            .lock()
            .expect("Could not lock callbacks configuration")
            .push(cb);
        self
    }

    /// Enables storing per-execution coverage data across all executions.
    /// When disabled (default), only the aggregate coverage and current execution coverage
    /// (for ExecutionObserver callbacks) are kept, significantly reducing memory usage.
    /// Enable this only if you need to query coverage for specific past executions.
    pub fn with_keep_per_execution_coverage(mut self, keep: bool) -> Self {
        self.0.keep_per_execution_coverage = keep;
        self
    }

    /// Sets predetermined values for named nondeterministic choices.
    ///
    /// The map keys are choice names, and values are 2D vectors where:
    /// - First dimension: thread index (0 = first thread to call this choice, 1 = second, etc.)
    /// - Second dimension: occurrence within that thread (0 = first call, 1 = second, etc.)
    ///
    /// If a choice is not found in the map, or if indices are out of bounds,
    /// the choice falls back to normal nondeterministic exploration.
    ///
    /// Example:
    /// ```ignore
    /// let mut choices = HashMap::new();
    /// choices.insert("my_choice".to_string(), vec![
    ///     vec![true, false, true],  // Thread 0: 1st=true, 2nd=false, 3rd=true
    ///     vec![false, false],        // Thread 1: 1st=false, 2nd=false
    /// ]);
    /// Config::builder().with_predetermined_choices(choices).build()
    /// ```
    pub fn with_predetermined_choices(mut self, choices: HashMap<String, Vec<Vec<bool>>>) -> Self {
        self.0.predetermined_choices = choices;
        self
    }

    /// Enables the symbolic (concolic) support (as in `condpor`).
    #[cfg(feature = "symbolic")]
    pub fn with_symbolic(mut self, enabled: bool) -> Self {
        self.0.symbolic = enabled;
        self
    }

    /// Sets predetermined values for global named nondeterministic choices.
    ///
    /// Unlike `with_predetermined_choices`, global choices return the same value
    /// for all calls with the same name, regardless of which thread calls it.
    ///
    /// Example:
    /// ```ignore
    /// let mut global = HashMap::new();
    /// global.insert("feature_flag".to_string(), true);
    /// Config::builder().with_predetermined_global_choices(global).build()
    /// ```
    pub fn with_predetermined_global_choices(mut self, choices: HashMap<String, bool>) -> Self {
        self.0.predetermined_global_choices = choices;
        self
    }

    /// Enables pretty printing of execution graphs in all output
    pub fn with_pretty_graph_printing(mut self, pretty: bool) -> Self {
        self.0.pretty_graph_printing = pretty;
        self
    }

    /// Consumes the builder and produces the [`Config`]
    pub fn build(self) -> Config {
        self.check_valid().0
    }
}

/// Model Checker API
///
/// Verifies `f` under the options specified in `conf`.
/// `f` acts as the main thread and may spawn other threads.
pub fn verify<F>(conf: Config, f: F) -> Stats
where
    F: Fn() + Send + Sync + 'static,
{
    if conf.parallel && conf.partitioned_parallelization {
        panic!("Cannot use both .with_parallel(true) and .with_partitioned_parallelization(true)");
    }

    let f = Arc::new(f);
    if conf.partitioned_parallelization {
        parallel_verify::verify_partitioned_rayon(conf, move || f())
    } else if conf.parallel {
        ExecutionPool::new(&conf).explore(&f)
    } else {
        let must = Rc::new(RefCell::new(Must::new(conf, false)));
        explore(&must, &f);
        let stats = must.borrow().stats();
        stats
    }
}

/// Model Checker API
///
/// Replays `f` using `replay_info`.
pub fn replay<F>(f: F, error_file: &str)
where
    F: Fn() + Send + Sync + 'static,
{
    let replay_str = std::fs::read_to_string(error_file).unwrap();
    let replay_info: ReplayInformation = serde_json::from_str(&replay_str).unwrap();

    // Enable verbose logging for counterexamples even if it wasn't enabled before.
    // This is sort of a hack until I can refactor `replay` to allow you to
    // pass a config to replay.
    replay_info.config().verbose = 2;

    let must = Rc::new(RefCell::new(Must::new(replay_info.config(), true)));
    let f = Arc::new(f);

    info!("Sorted Execution Graph:");
    info!("{}", replay_info.sorted_error_graph());

    // Add the error graph to this new instance of TraceForge
    must.borrow_mut().load_replay_information(replay_info);

    explore(&must, &f);
}

/// Estimates the number of executions the program needs
/// in order to be verified
// The return value can be `Inf` to denote the estimate is too large for a `f64` representation
//
pub fn estimate_execs<F>(f: F) -> f64
where
    F: Fn() + Send + Sync + 'static,
{
    estimate_execs_with_samples(f, 1000)
}

/// Same as [`estimate_execs`] but with a user-defined number of
/// samples
/// The return value can be `Inf` to denote the estimate is too large for a `f64` representation
pub fn estimate_execs_with_samples<F>(f: F, samples: u128) -> f64
where
    F: Fn() + Send + Sync + 'static,
{
    assert!(samples > 0);

    estimate_execs_with_config(Config::builder().build(), f, samples)
}

/// There is no way to write a counterexample file without using this function.
/// There is a good question though about what name we should offer this to
/// customers under.
pub fn estimate_execs_with_config<F>(mut config: Config, f: F, samples: u128) -> f64
where
    F: Fn() + Send + Sync + 'static,
{
    config.mode = ExplorationMode::Estimation;
    config.schedule_policy = SchedulePolicy::LTR;
    config.cons_type = ConsType::FIFO;

    let f = Arc::new(f);

    let num_samples = samples;
    let mut estimate_sum: f64 = 0.0;
    let mut nb_executions = 0;
    for _ in 0..num_samples {
        let must = Rc::new(RefCell::new(Must::new(config.clone(), false)));
        explore(&must, &f);
        estimate_sum += must.borrow().execs_est();
        let stats = must.borrow().stats();
        nb_executions += stats.execs + stats.block;
    }
    info!("[lib.rs] ESTIMATE ran {} executions", nb_executions);
    estimate_sum / (num_samples as f64)
}

pub(crate) fn explore<F>(must: &Rc<RefCell<must::Must>>, f: &Arc<F>)
where
    F: Fn() + Send + Sync + 'static,
{
    must.borrow_mut().started_at = Instant::now();
    Must::set_current(Some(must.clone()));
    // **F51.** `Drop for ContinuationPool` cannot free its stacks — it runs
    // from a thread-local destructor, and freeing means resuming each
    // continuation, which reads the generator crate's own thread-local,
    // forbidden during TLS destruction on Linux. So the `ManuallyDrop`
    // generator and its `mmap`ed stack survive the drop. `drain_and_free` is
    // the path that exists for this, and it must be called explicitly, during
    // normal execution.
    // Measured before the fix: **6 mappings per `verify` call** leaked here,
    // on the path of the public entry point.
    let pool = ContinuationPool::new();
    CONTINUATION_POOL.set(&pool, || loop {
        let f = Arc::clone(f);
        let execution = Execution::new(Rc::clone(must));
        Must::begin_execution(must);
        execution.run(move || f());
        if Must::complete_execution(must) {
            // `done` internally calls `run_metrics_after`
            break;
        }
    });
    pool.drain_and_free();
    // end of model checking
    must.borrow_mut().run_metrics_at_end();
}

/// This allows the caller to reuse a single pool across many explorations, avoiding
/// repeated mmap/munmap of green-thread stacks.
fn explore_with_pool<F>(must: &Rc<RefCell<must::Must>>, f: &Arc<F>)
where
    F: Fn() + Send + Sync + 'static,
{
    must.borrow_mut().started_at = Instant::now();
    Must::set_current(Some(must.clone()));
    loop {
        let f = Arc::clone(f);
        let execution = Execution::new(Rc::clone(must));
        Must::begin_execution(must);
        execution.run(move || f());
        if Must::complete_execution(must) {
            break;
        }
    }
    must.borrow_mut().run_metrics_at_end();
}

///
/// Monitor API
///
/// MonitorCreateFn is a type which packages up the sender and receiver's thread ID into
/// a new actor message which is of the right type for the monitor to receive
type MonitorCreateFn = fn(ThreadId, ThreadId, Val) -> Option<Val>;
/// MonitorAcceptorFn returns true if the monitor should receive this message.
/// It's better to return false here than to have the monitor receive the message and ignore
/// the message because if the monitor receives but ignores it, this reduces the optimization
/// of DPOR.
type MonitorAcceptorFn = fn(ThreadId, ThreadId, Val) -> bool;

pub fn spawn_monitor<F, T>(
    monitor_function: F,
    create_fn: MonitorCreateFn,
    acceptor_fn: MonitorAcceptorFn,
    monitor: Arc<Mutex<dyn Monitor>>,
) -> JoinHandle<T>
where
    F: FnOnce() -> T,
    F: Send + 'static,
    T: Message + 'static,
{
    ExecutionState::with(|s| s.must.borrow().validate_monitor_spawn(&s.curr_pos()));

    let jh = spawn_without_switch(
        monitor_function,
        Some("traceforge_runtime::monitor".to_string()),
        true,
        None,
        None,
    );

    // Register the monitor before calling switch(). You need to register it before
    // calling switch() because during replay, the replay execute the monitor first, find the monitor to
    // be blocked, and not run any more of the TraceForge program, which leads to a situation
    // where the monitor never gets registered at all during replay.
    let thread_id = jh.thread().id();
    ExecutionState::with(|s| {
        info!("[lib.rs] Registering monitor: {:?}", thread_id);

        let monitor_info = MonitorInfo {
            thread_id,
            create_fn,
            acceptor_fn,
            monitor_struct: monitor,
        };
        s.must.borrow_mut().handle_register_mon(monitor_info);
    });

    // Safe to switch() now
    switch();
    jh
}

/// Makes a value available for inspection at the end of an execution
pub fn publish<T: Message + 'static>(val: T) {
    ExecutionState::with(|s| {
        let thread_id = s.must.borrow().to_thread_id(s.current().id());
        s.must.borrow_mut().publish(thread_id, val);
    });
}

// Ensure that select has non-overlapping locations
fn validate_locs(locs: &Vec<&Loc>) {
    for (i, c1) in locs.iter().enumerate() {
        for c2 in locs.iter().skip(i + 1) {
            if c1 == c2 {
                std::io::stderr().flush().unwrap();
                panic!("Detected duplicate channel {:?} in select", c1);
            }
        }
    }
}

// Helper to query the execution about some necessary info
fn get_execution_state_info() -> (ThreadId, CommunicationModel) {
    ExecutionState::with(|s| {
        (
            s.curr_pos().thread,
            cons_to_model(s.must.borrow().config.cons_type),
        )
    })
}

// Validate that the message has the correct underlying type, and panic otherwise
fn expect_msg<T: 'static>(val: Val) -> T {
    match val.as_any().downcast::<T>() {
        Ok(v) => *v,
        Err(_) => {
            std::io::stderr().flush().unwrap();
            panic!(
                "wrong message return type; expecting {} but got {}",
                type_name::<T>(),
                val.type_name
            );
        }
    }
}

// A heterogenous select, only to be used for the async_recv implementation
pub(crate) fn select_val_block<'a, T: Message + 'static, U: Message + 'static>(
    // The main receiver
    primary: &'a Receiver<T>,
    // A secondary receiver, usually a one-shot-like channel whose communication model doesn't matter
    secondary: &'a Receiver<U>,
) -> (Val, usize) {
    let locs = iter::once(&primary.inner).chain(iter::once(&secondary.inner));
    // *Only* use main recv's communication model
    let comm = primary.comm;
    recv_val_block_with_tag(locs, comm, None, Annotation::Default)
}

///
/// Message API
///
/// Async API, unstable
pub fn async_recv_msg<T>(recv: &Receiver<T>) -> impl Future<Output = T>
where
    T: Message + Clone + 'static,
{
    futures::TryFutureExt::unwrap_or_else(spawn_receive(recv), |_| {
        std::io::stderr().flush().unwrap();
        panic!("Async receive future failed!")
    })
}

/// Select API, unstable
///
// TODO: If select_* are really necessary
// (given that one can directly use select on Futures),
// consider a macro that would allow heterogenous receives
// (select on Receivers of different types).
pub fn select_msg<'a, T: Message + 'static>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
) -> Option<(T, usize)> {
    let locs = recvs.map(|r| &r.inner);
    recv_msg_with_tag(locs, comm, None, Annotation::Default)
}

pub fn select_tagged_msg<'a, F, T>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> Option<(T, usize)>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    select_vec_tagged_msg(recvs, comm, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

pub fn select_vec_tagged_msg<'a, F, T>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> Option<(T, usize)>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let locs = recvs.map(|r| &r.inner);
    recv_msg_with_tag(
        locs,
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Default,
    )
}

pub fn select_msg_block<'a, T: Message + 'static>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
) -> (T, usize) {
    let locs = recvs.map(|r| &r.inner);
    recv_msg_block_with_tag(locs, comm, None, Annotation::Default)
}

pub fn select_tagged_msg_block<'a, F, T>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> (T, usize)
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    select_vec_tagged_msg_block(recvs, comm, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

pub fn select_vec_tagged_msg_block<'a, F, T>(
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> (T, usize)
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let locs = recvs.map(|r| &r.inner);
    recv_msg_block_with_tag(
        locs,
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Default,
    )
}

// Main API

/// Sends to `t` the message `v`
pub fn send_msg<T: Message + 'static>(t: ThreadId, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, None, &loc, comm, false, Annotation::Default)
}

/// Sends to `t` the message `v`, which can be lost
pub fn send_lossy_msg<T: Message + 'static>(t: ThreadId, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, None, &loc, comm, true, Annotation::Default)
}

/// Sends to `t` the message `v` tagged with 'tag
pub fn send_tagged_msg<T: Message + 'static>(t: ThreadId, tag: u32, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, Some(tag), &loc, comm, false, Annotation::Default)
}

/// Sends to `t` the message `v`, which can be lost, tagged with 'tag
pub fn send_tagged_lossy_msg<T: Message + 'static>(t: ThreadId, tag: u32, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, Some(tag), &loc, comm, true, Annotation::Default)
}

/// Sends to `t` the message `v` tagged with a vector 'tag
pub fn send_vec_tagged_msg<T: Message + 'static>(t: ThreadId, tag: Vec<u32>, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_vec_tag(v, Some(tag), &loc, comm, false, Annotation::Default)
}

/// Sends to `t` the message `v`, which can be lost, tagged with 'tag
pub fn send_vec_tagged_lossy_msg<T: Message + 'static>(t: ThreadId, tag: Vec<u32>, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_vec_tag(v, Some(tag), &loc, comm, true, Annotation::Default)
}

/// Helper for [`send_msg`] and [`send_tagged_msg`]
fn send_msg_with_tag<T: Message + 'static>(
    v: T,
    tag: Option<u32>,
    loc: &Loc,
    comm: CommunicationModel,
    lossy: bool,
    annotation: Annotation,
) {
    send_msg_with_vec_tag(v, tag.map(|t| vec![t]), loc, comm, lossy, annotation);
}

/// Suspend a thread whose choice point a probe has just recorded.
///
/// The handler recorded the label instead of installing it and returned a
/// placeholder; this gives the position back and yields, permanently — the
/// scheduler will not run a parked thread again during the probe. It therefore
/// never returns, and **no user code after the choice point runs**, which is
/// what makes a probe's offers correspond to what the program could do next
/// rather than to what it did after being handed a fabricated value.
fn probe_park() -> ! {
    // Give the position back. This is a defensive invariant rather than a
    // load-bearing one *today*: `prev_pos` moves the runtime's instruction
    // counter, not the graph, and a parked thread never runs again inside the
    // probe — deleting this line leaves the whole conformance suite green
    // (developer finding F-3). It is kept because it would become observable
    // the moment a parked continuation were resumable, and because leaving the
    // counter advanced past a label that was never installed is wrong on its
    // own terms.
    ExecutionState::with(|s| {
        s.prev_pos();
    });
    loop {
        switch();
    }
}

/// Helper for vector tagged message sending
fn send_msg_with_vec_tag<T: Message + 'static>(
    v: T,
    tag: Option<Vec<u32>>,
    loc: &Loc,
    comm: CommunicationModel,
    lossy: bool,
    annotation: Annotation,
) {
    let tag = normalize_vec_tag(tag);
    switch();
    let parked = ExecutionState::with(|s| {
        // creating the send label for the system send
        let pos = s.next_pos();
        let sender_tid = pos.thread;
        let val = Val::new(v);
        let mut monitor_msgs = MonitorSends::new();

        // Monitors can also observe explicit-channel messages.
        for (thread_id, mon) in s.must.borrow_mut().monitors().iter() {
            let monitor_accepts_this_msg = (mon.acceptor_fn)(pos.thread, sender_tid, val.clone());
            if monitor_accepts_this_msg {
                let mvalue = (mon.create_fn)(pos.thread, sender_tid, val.clone());
                if let Some(mv) = mvalue {
                    trace!(
                        "Produced value {:?} of type {}",
                        mv,
                        String::from(type_of(&mv))
                    );
                    monitor_msgs.insert(*thread_id, mv);
                }
            }
        }
        trace!(
            "[lib.rs] The number of required monitor messages {}",
            monitor_msgs.len()
        );

        // `P4-MIXED` M2: the annotation is recorded by the issuing thread, here.
        let slab = SendMsg::new(
            pos,
            SendLoc::new(loc, sender_tid, tag),
            comm,
            val,
            monitor_msgs,
            lossy,
        )
        .annotated(annotation);

        let maybe_stuck = s.must.borrow_mut().handle_send(slab);
        if s.must.borrow_mut().probe_take_just_parked() {
            return true;
        }
        maybe_stuck.iter().for_each(|r| {
            let task = match s.must.borrow().to_task_id(r.thread) {
                Some(task) => task,
                None => return,
            };
            let task = s.get_mut(task);
            if !task.is_stuck() {
                return;
            }
            // If task is stuck waiting for the send,
            // the instruction counter is exactly one instruction behind.
            if task.instructions as u32 == r.index - 1 {
                task.unstuck();
            }
        });
        false
    });
    if parked {
        probe_park();
    }
}

/// Returns a message from the thread queue or times out
pub fn recv_msg<T: Message + 'static>() -> Option<T> {
    let (loc, comm) = self_loc_comm();
    recv_msg_with_tag(iter::once(&loc), comm, None, Annotation::Default).map(|x| x.0)
}

/// Returns a tagged message from the thread queue or times out
pub fn recv_tagged_msg<F, T>(f: F) -> Option<T>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    recv_vec_tagged_msg(move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// Returns a vector-tagged message from the thread queue or times out
pub fn recv_vec_tagged_msg<F, T>(f: F) -> Option<T>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let (loc, comm) = self_loc_comm();
    recv_msg_with_tag(
        iter::once(&loc),
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Default,
    )
    .map(|x| x.0)
}

fn recv_msg_with_tag<'a, T: Message + 'static>(
    locs: impl Iterator<Item = &'a Loc>,
    comm: CommunicationModel,
    tag: Option<PredicateType>,
    annotation: Annotation,
) -> Option<(T, usize)> {
    recv_val_with_tag(locs, comm, tag, annotation).map(|(val, ind)| (expect_msg(val), ind))
}

fn recv_val_with_tag<'a>(
    locs: impl Iterator<Item = &'a Loc>,
    comm: CommunicationModel,
    tag: Option<PredicateType>,
    annotation: Annotation,
) -> Option<(Val, usize)> {
    let locs = locs.collect::<Vec<_>>();
    validate_locs(&locs);
    loop {
        switch();
        let locs = locs.clone();
        let tag = tag.clone();
        let (val, ind) = ExecutionState::with(|s| {
            let pos = s.next_pos();
            s.must.borrow_mut().handle_recv(
                RecvMsg::new(pos, RecvLoc::new(locs, tag), comm, None, true).annotated(annotation),
                false,
            )
        });
        if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
            probe_park();
        }
        if val.as_ref().is_some_and(Val::is_pending) {
            // The sender thread hasn't been executed far enough to reach the send label.
            // Block this thread and let the other threads run until the send is reached.
            ExecutionState::with(|s| {
                s.current_mut().stuck();
                s.prev_pos();
            });
        } else {
            return val.map(|v| (v, ind.unwrap()));
        }
    }
}

/// Returns a message from the queue.
pub fn recv_msg_block<T: Message + 'static>() -> T {
    let (loc, comm) = self_loc_comm();
    recv_msg_block_with_tag(iter::once(&loc), comm, None, Annotation::Default).0
}

/// Returns a message from the queue that matches `tag`
pub fn recv_tagged_msg_block<F, T>(f: F) -> T
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    recv_vec_tagged_msg_block(move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// Returns a message from the queue that matches a vector `tag`
pub fn recv_vec_tagged_msg_block<F, T>(f: F) -> T
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let (loc, comm) = self_loc_comm();
    recv_msg_block_with_tag(
        iter::once(&loc),
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Default,
    )
    .0
}

// ---------------------------------------------------------------------------
// Mixed visibility (`P4-MIXED` M3): every send and receive constructor's twin
// taking an explicit [`Visibility`] — the first argument after the thread —
// otherwise identical to its unannotated twin, which records `Default`.
// Annotations have no operational effect; conformance reads them through
// `obs::is_visible`, and a `Visible` annotation on a thread that is not declared
// visible is rejected at append under conformance (`obs::check_annotation`).
// ---------------------------------------------------------------------------

/// [`send_msg`] with an explicit visibility annotation: `(t, visibility, v)`.
pub fn send_msg_as<T: Message + 'static>(t: ThreadId, visibility: Visibility, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, None, &loc, comm, false, Annotation::Explicit(visibility))
}

/// [`send_lossy_msg`] with an explicit visibility annotation: `(t, visibility, v)`.
pub fn send_lossy_msg_as<T: Message + 'static>(t: ThreadId, visibility: Visibility, v: T) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(v, None, &loc, comm, true, Annotation::Explicit(visibility))
}

/// [`send_tagged_msg`] with an explicit visibility annotation (`t, α, tag, v`).
pub fn send_tagged_msg_as<T: Message + 'static>(
    t: ThreadId,
    visibility: Visibility,
    tag: u32,
    v: T,
) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(
        v,
        Some(tag),
        &loc,
        comm,
        false,
        Annotation::Explicit(visibility),
    )
}

/// [`send_tagged_lossy_msg`] with an explicit visibility annotation: `(t, visibility, tag, v)`.
pub fn send_tagged_lossy_msg_as<T: Message + 'static>(
    t: ThreadId,
    visibility: Visibility,
    tag: u32,
    v: T,
) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_tag(
        v,
        Some(tag),
        &loc,
        comm,
        true,
        Annotation::Explicit(visibility),
    )
}

/// [`send_vec_tagged_msg`] with an explicit visibility annotation: `(t, visibility, tag, v)`.
pub fn send_vec_tagged_msg_as<T: Message + 'static>(
    t: ThreadId,
    visibility: Visibility,
    tag: Vec<u32>,
    v: T,
) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_vec_tag(
        v,
        Some(tag),
        &loc,
        comm,
        false,
        Annotation::Explicit(visibility),
    )
}

/// [`send_vec_tagged_lossy_msg`] with an explicit visibility annotation: `(t, visibility, tag, v)`.
pub fn send_vec_tagged_lossy_msg_as<T: Message + 'static>(
    t: ThreadId,
    visibility: Visibility,
    tag: Vec<u32>,
    v: T,
) {
    let (loc, comm) = thread_loc_comm(t);
    send_msg_with_vec_tag(
        v,
        Some(tag),
        &loc,
        comm,
        true,
        Annotation::Explicit(visibility),
    )
}

/// [`recv_msg`] with an explicit visibility annotation (`α` first).
pub fn recv_msg_as<T: Message + 'static>(visibility: Visibility) -> Option<T> {
    let (loc, comm) = self_loc_comm();
    recv_msg_with_tag(
        iter::once(&loc),
        comm,
        None,
        Annotation::Explicit(visibility),
    )
    .map(|x| x.0)
}

/// [`recv_tagged_msg`] with an explicit visibility annotation (`α, f`).
pub fn recv_tagged_msg_as<F, T>(visibility: Visibility, f: F) -> Option<T>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    recv_vec_tagged_msg_as(visibility, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// [`recv_vec_tagged_msg`] with an explicit visibility annotation: `(visibility, f)`.
pub fn recv_vec_tagged_msg_as<F, T>(visibility: Visibility, f: F) -> Option<T>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let (loc, comm) = self_loc_comm();
    recv_msg_with_tag(
        iter::once(&loc),
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Explicit(visibility),
    )
    .map(|x| x.0)
}

/// [`recv_msg_block`] with an explicit visibility annotation: `(visibility)`.
pub fn recv_msg_block_as<T: Message + 'static>(visibility: Visibility) -> T {
    let (loc, comm) = self_loc_comm();
    recv_msg_block_with_tag(
        iter::once(&loc),
        comm,
        None,
        Annotation::Explicit(visibility),
    )
    .0
}

/// [`recv_tagged_msg_block`] with an explicit visibility annotation: `(visibility, f)`.
pub fn recv_tagged_msg_block_as<F, T>(visibility: Visibility, f: F) -> T
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    recv_vec_tagged_msg_block_as(visibility, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// [`recv_vec_tagged_msg_block`] with an explicit visibility annotation: `(visibility, f)`.
pub fn recv_vec_tagged_msg_block_as<F, T>(visibility: Visibility, f: F) -> T
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let (loc, comm) = self_loc_comm();
    recv_msg_block_with_tag(
        iter::once(&loc),
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Explicit(visibility),
    )
    .0
}

/// [`select_msg`] with an explicit visibility annotation (`α` first).
pub fn select_msg_as<'a, T: Message + 'static>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
) -> Option<(T, usize)> {
    let locs = recvs.map(|r| &r.inner);
    recv_msg_with_tag(locs, comm, None, Annotation::Explicit(visibility))
}

/// [`select_tagged_msg`] with an explicit visibility annotation: `(visibility, recvs, comm, f)`.
pub fn select_tagged_msg_as<'a, F, T>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> Option<(T, usize)>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    select_vec_tagged_msg_as(visibility, recvs, comm, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// [`select_vec_tagged_msg`] with an explicit visibility annotation: `(visibility, recvs, comm, f)`.
pub fn select_vec_tagged_msg_as<'a, F, T>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> Option<(T, usize)>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let locs = recvs.map(|r| &r.inner);
    recv_msg_with_tag(
        locs,
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Explicit(visibility),
    )
}

/// [`select_msg_block`] with an explicit visibility annotation: `(visibility, recvs, comm)`.
pub fn select_msg_block_as<'a, T: Message + 'static>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
) -> (T, usize) {
    let locs = recvs.map(|r| &r.inner);
    recv_msg_block_with_tag(locs, comm, None, Annotation::Explicit(visibility))
}

/// [`select_tagged_msg_block`] with an explicit visibility annotation: `(visibility, recvs, comm, f)`.
pub fn select_tagged_msg_block_as<'a, F, T>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> (T, usize)
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    select_vec_tagged_msg_block_as(visibility, recvs, comm, move |tid, tag| {
        let tag = tag.and_then(|tags| tags.first().copied());
        f(tid, tag)
    })
}

/// [`select_vec_tagged_msg_block`] with an explicit visibility annotation: `(visibility, recvs, comm, f)`.
pub fn select_vec_tagged_msg_block_as<'a, F, T>(
    visibility: Visibility,
    recvs: impl Iterator<Item = &'a &'a Receiver<T>>,
    comm: CommunicationModel,
    f: F,
) -> (T, usize)
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
    T: Message + 'static,
{
    let locs = recvs.map(|r| &r.inner);
    recv_msg_block_with_tag(
        locs,
        comm,
        Some(PredicateType(Arc::new(move |tid, tag| {
            f(tid, normalize_vec_tag(tag))
        }))),
        Annotation::Explicit(visibility),
    )
}

/// Helper function for [`recv_msg_block`] and [`recv_tagged_msg_block`]
fn recv_msg_block_with_tag<'a, T: Message + 'static>(
    locs: impl Iterator<Item = &'a Loc>,
    comm: CommunicationModel,
    tag: Option<PredicateType>,
    annotation: Annotation,
) -> (T, usize) {
    let (val, ind) = recv_val_block_with_tag(locs, comm, tag, annotation);
    (expect_msg(val), ind)
}

fn recv_val_block_with_tag<'a>(
    locs: impl Iterator<Item = &'a Loc>,
    comm: CommunicationModel,
    tag: Option<PredicateType>,
    annotation: Annotation,
) -> (Val, usize) {
    let locs = locs.collect::<Vec<_>>();
    validate_locs(&locs);
    loop {
        switch();
        let locs = locs.clone();
        let (val, ind) = ExecutionState::with(|s| {
            let pos = s.next_pos();
            s.must.borrow_mut().handle_recv(
                RecvMsg::new(pos, RecvLoc::new(locs, tag.clone()), comm, None, false)
                    .annotated(annotation),
                true,
            )
        });
        if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
            probe_park();
        }
        if let Some(box_msg) = val {
            if box_msg.is_pending() {
                // The joined thread has not finished executing yet,
                // so the End label doesn't have the value returned by the thread.
                // Block this thread and let the other thread finish.
                ExecutionState::with(|s| s.current_mut().stuck());
            } else {
                return (box_msg, ind.unwrap());
            }
        };

        ExecutionState::with(|s| s.prev_pos());
    }
}

/// Returns an order-insensitive collection of messages from the thread queue or times out (empty set)
pub fn inbox() -> Vec<Option<Val>> {
    inbox_with_bounds(0, None)
}

/// Returns an order-insensitive collection of messages from the queue that matches `tag`
pub fn inbox_with_tag<F>(f: F) -> Vec<Option<Val>>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
{
    inbox_with_tag_and_bounds(f, 0, None)
}

/// Returns an order-insensitive collection of messages from the queue that matches vector `tag`
pub fn inbox_with_vec_tag<F>(f: F) -> Vec<Option<Val>>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
{
    inbox_internal(Some(PredicateType(Arc::new(f))), 0, None)
}

/// Returns an order-insensitive collection of messages from the queue of at least `min` messages
/// and at most `max` if `max` != None
pub fn inbox_with_bounds(min: usize, max: Option<usize>) -> Vec<Option<Val>> {
    inbox_internal(None, min, max)
}

/// Returns an order-insensitive collection of messages that matches `tag` from the queue of at
/// least `min` messages and at most `max` if `max` != None
pub fn inbox_with_tag_and_bounds<F>(f: F, min: usize, max: Option<usize>) -> Vec<Option<Val>>
where
    F: Fn(ThreadId, Option<u32>) -> bool + 'static + Send + Sync,
{
    inbox_internal(
        Some(PredicateType(Arc::new(move |tid, tag| {
            let tag = tag.and_then(|tags| tags.first().copied());
            f(tid, tag)
        }))),
        min,
        max,
    )
}

/// Returns an order-insensitive collection of messages that matches vector `tag` from the queue of
/// at least `min` messages and at most `max` if `max` != None
pub fn inbox_with_vec_tag_and_bounds<F>(f: F, min: usize, max: Option<usize>) -> Vec<Option<Val>>
where
    F: Fn(ThreadId, Option<Vec<u32>>) -> bool + 'static + Send + Sync,
{
    inbox_internal(Some(PredicateType(Arc::new(f))), min, max)
}

fn inbox_internal(tag: Option<PredicateType>, min: usize, max: Option<usize>) -> Vec<Option<Val>> {
    let (loc, comm) = self_loc_comm();
    let locs = iter::once(&loc).collect::<Vec<_>>();
    validate_locs(&locs);

    loop {
        switch();
        let locs = locs.clone();
        let tag = tag.clone();
        let (vals, blocked, _pos) = ExecutionState::with(|s| {
            let pos = s.next_pos();
            let (vals, _inds, blocked) = s.must.borrow_mut().handle_inbox(Inbox::new(
                pos,
                RecvLoc::new(locs, tag),
                comm,
                None,
                min,
                max,
            ));
            (vals, blocked, pos)
        });

        if blocked {
            ExecutionState::with(|s| s.prev_pos());
            continue;
        }

        let stuck = vals.iter().flatten().any(Val::is_pending);
        if stuck {
            ExecutionState::with(|s| {
                s.current_mut().stuck();
                s.prev_pos();
            });
        } else {
            return vals;
        }
    }
}

/// Models a nondeterministic choice in the model
/// #[deprecated(since="0.2", note="please use `<bool>::nondet()` instead")]
pub fn nondet() -> bool {
    switch();
    let toss = ExecutionState::with(|s| {
        let pos = s.next_pos();
        let toss = s.must.borrow_mut().gen_bool();
        s.must.borrow_mut().handle_ctoss(CToss::new(pos, toss))
    });
    if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
        probe_park();
    }
    toss
}
#[deprecated(
    since = "0.2.0",
    note = "please use `nondet()` or `<bool>::nondet()` instead"
)]
pub fn coin_toss() -> bool {
    nondet()
}

/// Models a named nondeterministic boolean choice.
///
/// Named choices allow users to provide predetermined values via configuration,
/// which can be useful for:
/// - Reproducing specific behaviors
/// - Directed testing
/// - Reducing state space by fixing certain choices
///
/// If predetermined values are configured for this choice name, they will be used.
/// Otherwise, the choice falls back to normal nondeterministic exploration.
///
/// Thread indices are assigned lazily (on first call to any named choice by that thread),
/// so index 0 = first thread to use named choices, index 1 = second thread, etc.
///
/// # Example
/// ```ignore
/// use amzn_must::{named_nondet, Config};
/// use std::collections::HashMap;
///
/// // Configure predetermined values
/// let mut choices = HashMap::new();
/// choices.insert("retry".to_string(), vec![
///     vec![true, false, true],  // Thread 0: retry on 1st and 3rd attempts
///     vec![false],               // Thread 1: don't retry
/// ]);
///
/// amzn_must::verify(
///     Config::builder()
///         .with_predetermined_choices(choices)
///         .build(),
///     || {
///         if named_nondet("retry") {
///             // retry logic
///         }
///     }
/// );
/// ```
pub fn named_nondet(name: &str) -> bool {
    switch();
    let toss = ExecutionState::with(|s| {
        let pos = s.next_pos();

        let mut must = s.must.borrow_mut();

        // Global choice path: if this name is configured as a global choice,
        // return the same value for all threads and all occurrences.
        if must.config.predetermined_global_choices.contains_key(name) {
            if let Some(&value) = must.global_named_choices.get(name) {
                // Already resolved — reuse cached value
                return must.handle_ctoss_predetermined(
                    CToss::new(pos, value).with_name(name.to_string()),
                    value,
                );
            }
            // First call — use the predetermined global value and cache it
            let value = must.config.predetermined_global_choices[name];
            must.global_named_choices.insert(name.to_string(), value);
            return must.handle_ctoss_predetermined(
                CToss::new(pos, value).with_name(name.to_string()),
                value,
            );
        }

        // Use the thread's filtered_origination_vec as the map key instead of ThreadId.
        // Filtered origination vecs count only thread creations (excluding internal framework threads),
        // making them more stable across executions than event indices or raw origination vecs.
        // ThreadIds can change when scheduling decisions differ.
        let filtered_origination_vec = must.thread_filtered_origination_vec_from_tid(pos.thread);
        let origination_vec = must.thread_origination_vec(pos.thread); // Keep for debugging output

        // Get thread index for this choice name with incremental freezing
        // Each choice name has independent thread indexing
        // Once a (choice_name, filtered_origination_vec) pair is assigned an index, it's frozen for the entire exploration
        let thread_idx = if let Some(name_map) = must.thread_index_map.get(name) {
            if let Some(&idx) = name_map.get(&filtered_origination_vec) {
                // Already assigned (and frozen)
                idx
            } else {
                // Thread not yet assigned for this choice name - assign and freeze immediately
                let idx = *must.next_thread_index.get(name).unwrap_or(&0);
                must.next_thread_index.insert(name.to_string(), idx + 1);

                // Add to current execution mapping
                must.thread_index_map
                    .entry(name.to_string())
                    .or_insert_with(HashMap::new)
                    .insert(filtered_origination_vec.clone(), idx);

                // Immediately freeze this assignment for the rest of the exploration
                if let Some(ref mut frozen) = must.frozen_thread_index_map {
                    frozen
                        .entry(name.to_string())
                        .or_insert_with(HashMap::new)
                        .insert(filtered_origination_vec.clone(), idx);
                    debug!(
                        "Assigned and froze thread index {} to filtered_origination_vec {:?} (origination_vec {:?}) for choice '{}'",
                        idx, filtered_origination_vec, origination_vec, name
                    );
                }

                debug!(
                    "[named_nondet] Index assignment for choice '{}': \
                     thread_idx={}, filtered_origination_vec={:?}, origination_vec={:?}, thread={}\n\
                     Graph:\n{}",
                    name, idx, filtered_origination_vec, origination_vec, pos.thread, must.print_graph(None)
                );

                idx
            }
        } else {
            // No mapping for this choice name yet - create and freeze immediately
            let idx = 0;
            must.next_thread_index.insert(name.to_string(), 1);

            // Add to current execution mapping
            let mut name_map = HashMap::new();
            name_map.insert(filtered_origination_vec.clone(), idx);
            must.thread_index_map.insert(name.to_string(), name_map);

            // Immediately freeze this assignment for the rest of the exploration
            if let Some(ref mut frozen) = must.frozen_thread_index_map {
                let mut frozen_name_map = HashMap::new();
                frozen_name_map.insert(filtered_origination_vec.clone(), idx);
                frozen.insert(name.to_string(), frozen_name_map);
                debug!(
                    "Assigned and froze thread index {} to filtered_origination_vec {:?} (origination_vec {:?}) for choice '{}'",
                    idx, filtered_origination_vec, origination_vec, name
                );
            }

            debug!(
                "[named_nondet] Index assignment for choice '{}': \
                 thread_idx={}, filtered_origination_vec={:?}, origination_vec={:?}, thread={}\n\
                 Graph:\n{}",
                name,
                idx,
                filtered_origination_vec,
                origination_vec,
                pos.thread,
                must.print_graph(None)
            );

            idx
        };

        // Get and increment occurrence counter for this (name, thread_idx) pair
        let occurrence = must
            .choice_occurrence_counters
            .entry((name.to_string(), thread_idx))
            .or_insert(0);
        let current_occurrence = *occurrence;
        *occurrence += 1;

        // Check if we have a predetermined value for this choice
        let predetermined_value = must
            .config
            .predetermined_choices
            .get(name)
            .and_then(|thread_choices| thread_choices.get(thread_idx))
            .and_then(|choices| choices.get(current_occurrence))
            .copied();

        if let Some(value) = predetermined_value {
            debug!(
                "Using predetermined value {} for choice '{}' [thread_idx={}, occurrence={}]",
                value, name, thread_idx, current_occurrence
            );
            // Use handle_ctoss_predetermined which now handles both replay and handle modes
            return must.handle_ctoss_predetermined(
                CToss::new(pos, value).with_name(name.to_string()),
                value,
            );
        }

        // Fallback to nondeterministic exploration (handles both replay and handle modes)
        debug!(
            "Using nondeterministic exploration for choice '{}' [thread_idx={}, occurrence={}]",
            name, thread_idx, current_occurrence
        );

        // Assert: if predetermined choices exist for this choice name but there is
        // no entry for this thread_idx, something is likely wrong. This can indicate
        // origination_vec instability: the thread got a shifted filtered_origination_vec, was
        // assigned a new index beyond the configured predetermined range.
        if let Some(thread_choices) = must.config.predetermined_choices.get(name) {
            if thread_choices.get(thread_idx).is_none() {
                let frozen_map_str = must
                    .frozen_thread_index_map
                    .as_ref()
                    .map(|fm| format!("{:#?}", fm))
                    .unwrap_or_else(|| "None".to_string());
                std::io::stderr().flush().unwrap();
                debug!(
                    "[named_nondet] Choice '{}' has {} predetermined thread entries \
                     but thread_idx={} has no entry (occurrence={}).\n\
                     This indicates lack of predetermined values.\n\
                     Thread: {}\n\
                     Filtered origination vec: {:?}\n\
                     Origination vec: {:?}\n\
                     Frozen thread index map:\n{}\n\
                     Graph:\n{}",
                    name,
                    thread_choices.len(),
                    thread_idx,
                    current_occurrence,
                    pos.thread,
                    filtered_origination_vec,
                    origination_vec,
                    frozen_map_str,
                    must.print_graph(None)
                );
            }
        }

        // Release the mutable borrow so gen_bool() and handle_ctoss() can each borrow independently.
        drop(must);
        let toss = s.must.borrow_mut().gen_bool();
        s.must
            .borrow_mut()
            .handle_ctoss(CToss::new(pos, toss).with_name(name.to_string()))
    });
    if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
        probe_park();
    }
    toss
}

use crate::monitor_types::{Monitor, MonitorResult};
use std::ops::{Range, RangeInclusive};
use std::sync::Mutex;

pub trait TypeNondet {
    fn nondet() -> Self;
}

impl TypeNondet for bool {
    fn nondet() -> Self {
        switch();
        let toss = ExecutionState::with(|s| {
            let pos = s.next_pos();
            let toss = s.must.borrow_mut().gen_bool();
            s.must.borrow_mut().handle_ctoss(CToss::new(pos, toss))
        });
        if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
            probe_park();
        }
        toss
    }
}

pub trait Nondet<T> {
    // By making the nondet function take a reference, this means that the
    // range does not get moved / consumed, so it can be used multiple times without
    // forcing the caller to clone it.
    // This seems appropriate since the member functions used within nondet(),
    // namely `start` and `end` can be called using a const reference; they don't
    // need a stronger mutable reference or a copy.
    fn nondet(&self) -> T;
}

impl Nondet<usize> for RangeInclusive<usize> {
    fn nondet(&self) -> usize {
        switch();
        let choice = ExecutionState::with(|s| {
            let pos = s.next_pos();
            if self.start() > self.end() {
                panic!("Range {:?} is not well-formed", self)
            }
            let mut r = RangeInclusive::new(*self.start(), *self.end());
            s.must.borrow_mut().handle_choice(Choice::new(pos, &mut r))
        });
        if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
            probe_park();
        }
        choice
    }
}

impl Nondet<usize> for Range<usize> {
    fn nondet(&self) -> usize {
        switch();
        let choice = ExecutionState::with(|s| {
            let pos = s.next_pos();
            if self.start >= self.end {
                panic!("Range {:?} is not well-formed", self)
            }
            let mut r = RangeInclusive::new(self.start, self.end - 1);
            s.must.borrow_mut().handle_choice(Choice::new(pos, &mut r))
        });
        if ExecutionState::with(|s| s.must.borrow_mut().probe_take_just_parked()) {
            probe_park();
        }
        choice
    }
}

/// Provides a sampler from random values
/// This requires that you are running TraceForge in statistical mode
#[doc(hidden)]
pub fn sample<
    T: Clone + std::fmt::Debug + Serialize + for<'a> Deserialize<'a>,
    D: Distribution<T>,
>(
    distr: D,
    max_samples: usize,
) -> T {
    ExecutionState::with(|s| {
        let pos = s.next_pos();
        let mut must = s.must.borrow_mut();
        must.handle_sample(pos, distr, max_samples)
    })
}

/// Blocks (stops) the exploration if `cond` is `false`.
///
/// The purpose of assume!(x) is to tell TraceForge that the current execution should
/// not be explored any more if x (any boolean condition) is false.
///
/// More importantly, the entire tree of executions which proceed from a false
/// assumption should not be explored any more either.
///
/// Note: Using tagged receives (`recv_tagged_msg_block`) can often be used for the
/// same purpose, with even more efficiency. `assume(false)` can stop the current
/// execution, but `recv_tagged_msg_block` can stop the unwanted execution from
/// ever being generated.
///
/// This is very useful if the creator of the model knows something about the model
/// that TraceForge does not know. For example, suppose that you have the following code:
///
/// ```ignore
/// let mut sum = 0;
/// for i in 0..5 {
///     let n: i32 = traceforge::recv_msg_block();
///     sum += n;
/// }
/// ```
///
/// If there are 5 messages to deliver, received from different senders, there
/// are 5! = 120 different orders in which the messages could be delivered, and
/// TraceForge will try all of them. But the order does not matter for purposes of computing a
/// sum. So you could write:
///
/// ```ignore
/// let mut sum = 0;
/// let mut prev = std::i32::MIN;
/// for i in 0..5 {
///     let n: i32 = recv_msg_block();
///     assume!(n >= prev);
///     prev = n;
///     sum += n;
/// }
/// ```
///
/// This new loop only explores executions where the values are increasing order.
/// If the values are distinct, this will mean that there is only one canonical execution
/// which will be explored after exiting the loop. It will require 120x fewer executions
/// by TraceForge in order to explore the remainder of the program.
#[macro_export]
macro_rules! assume {
    ($bool:expr) => {
        $crate::assume_impl($bool, Some((stringify!($bool), file!(), line!())));
    };
}

/// Blocks the exploration if `cond` is `false`.
#[deprecated(note = "Use assume!(x) instead to get more information.")]
pub fn assume(cond: bool) {
    assume_impl(cond, None)
}

// Used by the macro `assume!`. Not intended to be invoked directly.
#[doc(hidden)]
pub fn assume_impl(cond: bool, macro_info: Option<(&str, &str, u32)>) {
    switch();
    if !cond {
        match macro_info {
            Some((descr, file, line)) => {
                log::info!(
                    "This execution is ending because `assume!({})` is false at {}:{}",
                    descr,
                    file,
                    line
                );
            }
            None => {
                log::info!("This execution is ending because `assume(???)` is false.");
                log::warn!("Use macro `assume!(x)` instead to get better debug information.");
            }
        }
        ExecutionState::with(|s| {
            let pos = s.next_pos();
            s.must
                .borrow_mut()
                .handle_block(Block::new(pos, BlockType::Assume))
        });
        switch();
    }
}

/// TraceForge's wrapper for an assertion. It behaves similarly to the system's `assert!`
/// but allows the underlying model checker to continue exploration even if an assertion
/// violation has been found.
///
/// You can have both the system `assert!` and TraceForge's `assert` in a model. The system `assert!`
/// panics on failure, but TraceForge's assert can carry on with the search if the `keep_going_after_error`
/// flag is set in the configuration.
pub fn assert(cond: bool) {
    assert_inner(cond, None)
}

/// [`assert`] with a message (P5 amendment 1, addendum 1). The message is kept with the failed
/// assertion: under `--assertions-as-err` a failed `assert_msg` in a thread other than main ends
/// that thread's witness with `ERROR(<msg>)`. Otherwise it behaves exactly as [`assert`].
pub fn assert_msg(cond: bool, msg: &str) {
    assert_inner(cond, if cond { None } else { Some(msg.to_owned()) })
}

fn assert_inner(cond: bool, msg: Option<String>) {
    if !cond {
        // `P4-ENUMERATOR` criterion 9: inside a conformance **probe** of the
        // specification, a failed assertion is installed and the thread is
        // suspended — nothing printed, stored, persisted or panicked. The
        // inner search reads the `Block(Assert)` off the probe's output and
        // aborts the run with `SpecNotAssertionSafe`. Taken ahead of the
        // `keep_going_after_error` test and independent of it.
        let probing = ExecutionState::with(|s| {
            if !s.must.borrow().probe_active() {
                return false;
            }
            let pos = s.next_pos();
            s.must
                .borrow_mut()
                .handle_block(Block::assert(pos, msg.clone()));
            true
        });
        if probing {
            // Suspend **without** `prev_pos` and without recording an offer:
            // the installed `Block(Assert)` at `i == pos.index` is what keeps
            // the thread off the schedule (`is_thread_runnable`'s `Assert`
            // arm). `probe_park` would hand the position back and make the
            // thread runnable forever; `ProbeCtx::record` would offer a
            // non-choice-point. Outside the `ExecutionState` borrow, since
            // `switch` re-enters it.
            loop {
                switch();
            }
        }
        // P5 amendment 1 (B9): under `--assertions-as-err` a failed assertion outside main is
        // summarised: the thread stops at it (suspended below, as in a probe, so no later
        // operation of its user code runs) and a join of it returns `Err` (`Must::handle_tjoin`).
        let summarised = ExecutionState::with(|s| {
            let pos = s.next_pos();

            let mut must = s.must.borrow_mut();
            let summarised =
                must.config().assertions_as_err && pos.thread != crate::thread::main_thread_id();
            if must.conf_active() {
                // §4.4. Conformance forces `keep_going_after_error`, so this
                // branch is taken ahead of the flag test below rather than
                // inside it, and it does not reach `persist_task_failure`.
                let name = if let Some(task) = s.try_current() {
                    task.name()
                        .unwrap_or_else(|| format!("task-{:?}", task.id().0))
                } else {
                    "<unknown>".into()
                };
                must.conf_assert_failure(name, pos, msg.clone());
                return summarised;
            }
            if must.config().keep_going_after_error {
                let name = if let Some(task) = s.try_current() {
                    task.name()
                        .unwrap_or_else(|| format!("task-{:?}", task.id().0))
                } else {
                    "<unknown>".into()
                };
                // block the current execution but continue
                must.handle_block(Block::assert(pos, msg.clone()));
                // the assertion violation is reported only if the execution graph is consistent
                // needed for semantics like Mailbox which generate executions under causal delivery and which need to be filtered to satisfy the stronger mailbox semantics
                if must.is_consistent() {
                    let message = persist_task_failure(name, Some(pos));
                    info!("Persisted failure {message}");
                }
            } else {
                // call system assert and panic
                // Add a block node to the graph
                must.handle_block(Block::assert(pos, msg.clone()));
                // as above, we report the assertion violation only if the execution graph is consistent
                if must.is_consistent() {
                    info!("Error Detected!");
                    println!("{}", must.print_graph(None));
                    // The graph is completely generated, now build the linearization
                    must.store_replay_information(Some(pos));
                    std::io::stderr().flush().unwrap();
                    // Report the failure
                    assert!(cond);
                }
            }
            summarised
        });
        if summarised {
            loop {
                switch();
            }
        }
    }
}

/// Spawns a new thread symmetric to `tid`
pub fn spawn_symmetric<F, T>(f: F, tid: crate::thread::ThreadId) -> crate::thread::JoinHandle<T>
where
    F: FnOnce() -> T,
    F: Send + 'static,
    T: Message + 'static,
{
    let jh = crate::thread::spawn_without_switch(f, None, false, None, Some(tid));
    switch();
    jh
}

// This function is public so that it can be invoked from within the expansion of the
// Monitor macro; it should not be directly invoked from customer models.
#[doc(hidden)]
pub fn invoke_on_stop(monitor: &mut dyn Monitor) -> MonitorResult {
    Must::invoke_on_stop(monitor)
}
