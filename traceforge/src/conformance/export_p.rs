//! `PAR-EXPORT`: the summary export on the partitioned Must
//! (`criteria/PAR-EXPORT.md`), what `export --threads N` runs above one thread.
//!
//! **The run** is the specification phase of SVerify-P (`sverify_p.rs`, whose
//! `phase` is private to that frozen file): `verify_partitioned_rayon_with`
//! with a completion sink in every worker `Must`, its context in
//! `ConfMode::EnumeratePartitioned`.
//!
//! **Encoding per graph.** The sequential export records thread names over the
//! run and encodes at its end. Here every completion is encoded under the names
//! of its own graph, and the **line is the summary's identity**: two graphs with
//! equal `CompactSummary` and different thread names give two lines. A thread id
//! in a value must name a thread of that graph.
//!
//! **The merged result** maps a line to a fixed-size record. Worker maps are
//! flushed by move at `flush_entries` lines and at every task's end. A line met
//! with two signature-shape hashes refuses with `Collision` (X1): the hash holds
//! the observation kinds and the concrete message types, not values, so thread
//! renumbering leaves it alone, while `i32(1)` and `u32(1)`, whose encodings are
//! equal, do not meet. Two unequal values of one concrete type that encode alike
//! are not refused: this path keeps no values to compare.
//!
//! **The file** has the sequential header and the lines sorted bytewise, so its
//! bytes do not depend on the run. It is streamed to `<path>.tmp`, each line
//! dropped as it is written, and renamed into place; gzip-compressed when the
//! path ends in `.gz` (`N2`, `summary_io.rs`).

use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use crate::conformance::compact::{CompactSummary, SigHash};
use crate::conformance::config::{ConfConfig, IndexKind};
use crate::conformance::ctx::{ConfCtx, ConfMode, DiagnosticReason, SinkVerdict};
use crate::conformance::interchange::{
    encode_declared, encode_generic, header_line, line_of_keyed, model_name, payload_fault,
    reads_thread_name, record_thread_names, ExportError, ExportHeader, ExportStats, FaultKind,
    FaultSet, ThreadNames,
};
use crate::conformance::measure::Shape;
use crate::conformance::summary_io::{gz_by_name, SummaryWriter};
use crate::exec_graph::ExecutionGraph;
use crate::must::Must;
use crate::parallel_verify::{verify_partitioned_rayon_with, CancelToken, PartitionHooks};

/// What is held per distinct line.
#[derive(Clone, Copy)]
struct Record {
    hash: SigHash,
}

/// A thread's state for the `Must` it serves, kept across that `Must`'s tasks.
struct Worker {
    lines: HashMap<String, Record>,
    /// The context's `executions`, errors and diagnostics already pushed: the
    /// context keeps growing across the tasks a cached `Must` serves.
    flushed: (usize, usize, usize),
    acc: Acc,
}

/// What the workers sum.
#[derive(Default)]
struct Acc {
    executions: usize,
    graphs: usize,
    complete: usize,
    blocked: usize,
    errors: usize,
    /// B9: executions with a failed assertion outside main only, and with one in main.
    assertions: usize,
    main_asserts: usize,
    summarise: Duration,
    /// Graph and summary counters over successful summarised executions.
    shape: Shape,
    /// The most lines a worker map held at a flush.
    max_worker_lines: usize,
}

impl Acc {
    fn add(&mut self, o: Acc) {
        self.executions += o.executions;
        self.graphs += o.graphs;
        self.complete += o.complete;
        self.blocked += o.blocked;
        self.errors += o.errors;
        self.assertions += o.assertions;
        self.main_asserts += o.main_asserts;
        self.summarise += o.summarise;
        self.shape.merge(&o.shape);
        self.max_worker_lines = self.max_worker_lines.max(o.max_worker_lines);
    }
}

thread_local! {
    static WORKER: RefCell<Option<Worker>> = const { RefCell::new(None) };
}

/// The merged lines: the in-memory map, or (`export --stream --threads N`) the line spill, which keeps
/// a 128-bit hash per distinct line and spills the lines to sorted chunks (`line_spill.rs`).
enum Merged {
    Map(HashMap<String, Record>),
    Spill(super::line_spill::LineSpill, usize),
}

/// Empties the merged lines when dropped, so that a spill (and its chunk directory) never outlives
/// the export call: on a return the value was already taken out; on a panic unwinding through the
/// run, this drop takes it, while the pool's cached `Must`s may keep `Shared` alive longer.
struct TakeMergedOnDrop(Arc<Shared>);

impl Drop for TakeMergedOnDrop {
    fn drop(&mut self) {
        if let Ok(mut m) = self.0.merged.lock() {
            *m = Merged::Map(HashMap::new());
        }
    }
}

struct Shared {
    merged: Mutex<Merged>,
    #[cfg(test)]
    spill_fail_at: Option<usize>,
    #[cfg(test)]
    spill_adds: std::sync::atomic::AtomicUsize,
    acc: Mutex<Acc>,
    /// The first refusal that stops the run (a role check, an I/O error); the only thing that
    /// cancels the token outside a test.
    first: Mutex<Option<ExportError>>,
    /// The encoding, collision and payload faults, the least per kind; they do not stop
    /// the run, and the sequential export's precedence picks the one reported.
    faults: Mutex<FaultSet>,
    cancel: Arc<CancelToken>,
    #[cfg(test)]
    completions: std::sync::atomic::AtomicUsize,
}

impl Shared {
    fn refuse(&self, e: ExportError) {
        {
            let mut first = self.first.lock().expect("conformance: export-p's refusal");
            if first.is_none() {
                *first = Some(e);
            }
        }
        self.cancel.cancel();
    }

    fn fault(&self, f: FaultSet) {
        if !f.is_empty() {
            self.faults
                .lock()
                .expect("conformance: export-p's faults")
                .merge(f);
        }
    }

    /// By move, under one lock; a line already there keeps its record.
    fn flush(&self, lines: HashMap<String, Record>) {
        let mut collisions = FaultSet::default();
        let mut io = None;
        {
            let mut merged = self.merged.lock().expect("conformance: export-p's lines");
            match &mut *merged {
                Merged::Map(merged) => {
                    for (line, r) in lines {
                        match merged.entry(line) {
                            Entry::Vacant(e) => {
                                e.insert(r);
                            }
                            Entry::Occupied(e) => {
                                if e.get().hash != r.hash {
                                    collisions.add_collision(e.key().clone());
                                }
                            }
                        }
                    }
                }
                Merged::Spill(sp, bytes) => {
                    for (line, r) in lines {
                        let len = line.len();
                        // Test seam: an injected failure takes the same result branch as a
                        // failed write of the spill.
                        #[cfg(test)]
                        let injected = {
                            let n = self
                                .spill_adds
                                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                            self.spill_fail_at.is_some_and(|k| n >= k)
                        };
                        #[cfg(not(test))]
                        let injected = false;
                        let added = if injected {
                            Err(std::io::Error::other("injected spill failure (test seam)"))
                        } else {
                            sp.add(line.clone(), r.hash)
                        };
                        match added {
                            Ok(super::line_spill::Added::New) => *bytes += len,
                            Ok(super::line_spill::Added::Seen) => {}
                            Ok(super::line_spill::Added::Collision) => {
                                collisions.add_collision(line);
                            }
                            Err(e) => {
                                io = Some(e.to_string());
                                break;
                            }
                        }
                    }
                }
            }
        }
        self.fault(collisions);
        if let Some(e) = io {
            self.refuse(ExportError::Io(e));
        }
    }
}

/// `export_partitioned`'s test seam; inert outside tests.
#[derive(Clone, Copy, Default)]
pub(crate) struct ExportPSeams {
    /// Cancel the token at this many completions, with no refusal.
    #[cfg(test)]
    pub(crate) cancel_at: Option<usize>,
    /// `--stream`: the spill's chunk size in bytes (default `line_spill::CHUNK_BYTES`).
    #[cfg(test)]
    pub(crate) chunk_bytes: Option<usize>,
    /// `--stream`: the spill's adds fail with an I/O error from this many lines on.
    #[cfg(test)]
    pub(crate) spill_fail_at: Option<usize>,
}

/// An export and what it held at its largest.
pub(crate) struct ExportPRun {
    pub(crate) stats: ExportStats,
    /// The most lines a worker map held at a flush.
    pub(crate) max_worker_lines: usize,
    /// The distinct lines' UTF-8 bytes, the merged map's strings.
    pub(crate) merged_bytes: usize,
    /// Test-only, `--stream`: the spill's peak buffered bytes and the chunks it wrote
    /// before the final merge.
    #[cfg(test)]
    pub(crate) spill_peak_bytes: usize,
    #[cfg(test)]
    pub(crate) spill_chunks: usize,
}

/// One completion: its line under its own graph's names, or its faults, as the
/// sequential `--stream` export finds them: with the payload check; on a failure, the payload
/// faults and the line encoded unchecked, every value of it. A line that encodes unchecked is
/// kept (its payload fault is reported, the line still meets the others).
fn line_of_graph(
    g: &ExecutionGraph,
    s: &CompactSummary,
    names: &[String],
    visible: &[String],
    roles: &[String],
    faults: &mut FaultSet,
) -> Option<String> {
    let mut threads = ThreadNames::new();
    record_thread_names(g, &mut threads);
    let checked = line_of_keyed(&s.sig, &s.ord, names, &|v| {
        encode_declared(v, &threads, Some((g, roles)))
    });
    if let Ok(line) = checked {
        return Some(line);
    }
    if let Some((k, e)) = payload_fault(&s.sig, g, visible, roles) {
        faults.add(FaultKind::Payload, k, e);
    }
    let (r, touched) = reads_thread_name(|| {
        line_of_keyed(&s.sig, &s.ord, names, &|v| encode_generic(v, &threads))
    });
    match r {
        Ok(line) => Some(line),
        Err(f) => {
            let (k, e) = *f;
            let e = match e {
                ExportError::Thread { type_name, reason } => ExportError::Thread {
                    type_name,
                    reason: reason.replace("thread of the run", "thread of this graph"),
                },
                other => other,
            };
            let kind = if touched {
                FaultKind::NamedEncoding
            } else {
                FaultKind::Encoding
            };
            faults.add(kind, k, e);
            None
        }
    }
}

/// The header, then the lines in the order given, each dropped as it is
/// written, to `<path>.tmp`, renamed into place: the path holds its earlier
/// content or the whole export, and no `.tmp` stays behind (X4). A path ending in `.gz` is
/// written gzip-compressed (`N2`, `summary_io.rs`); its decompressed bytes are the plain file's.
pub(crate) fn write_lines<I>(path: &Path, header: &str, lines: I) -> Result<(), ExportError>
where
    I: Iterator<Item = String>,
{
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(".tmp");
    let tmp = PathBuf::from(tmp);
    let written = SummaryWriter::create(&tmp, gz_by_name(path))
        .and_then(|mut w| {
            writeln!(w, "{header}")?;
            for line in lines {
                w.write_all(line.as_bytes())?;
                w.write_all(b"\n")?;
            }
            w.finish()
        })
        .and_then(|()| fs::rename(&tmp, path));
    written.map_err(|e| {
        let _ = fs::remove_file(&tmp);
        ExportError::Io(format!("{}: {e}", path.display()))
    })
}

/// `cc` is an `Engine::SverifyP` configuration with its `threads`.
pub(crate) fn export_partitioned<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
) -> Result<ExportStats, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_partitioned_with(cc, program, header, path, ExportPSeams::default()).map(|r| r.stats)
}

/// `export --stream --threads N`: [`export_partitioned`] with the merged lines spilled to sorted
/// chunks beside the output and merged at the end (`line_spill.rs`), instead of held in memory. The
/// file is the in-memory partitioned export's; only a 128-bit hash per distinct line (and its
/// shape hash) is held, besides the workers' maps (each at most `flush_entries` lines).
pub(crate) fn export_partitioned_stream<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
) -> Result<ExportStats, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_partitioned_inner(cc, program, header, path, ExportPSeams::default(), true)
        .map(|r| r.stats)
}

/// [`export_partitioned`] with the test seam and the storage record.
pub(crate) fn export_partitioned_with<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
    seams: ExportPSeams,
) -> Result<ExportPRun, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    export_partitioned_inner(cc, program, header, path, seams, false)
}

pub(crate) fn export_partitioned_inner<P>(
    cc: &ConfConfig,
    program: P,
    header: &ExportHeader,
    path: &Path,
    seams: ExportPSeams,
    stream: bool,
) -> Result<ExportPRun, ExportError>
where
    P: Fn() + Send + Sync + 'static,
{
    let _ = &seams;
    if cc.index != IndexKind::Set {
        return Err(ExportError::NotSet);
    }
    let model = model_name(cc.config.cons_type)?;
    let names = super::interchange::checked_names(&cc.visible)?;
    let roles = super::interchange::declared_roles(&names, &cc.payload_names)?;
    crate::conformance::assert_config_in_scope(&cc.config, "export");
    let mut config = cc.config.clone();
    config.max_iterations = None;
    config.partitioned_parallelization = true;
    config.partitioned_num_threads = Some(cc.threads);

    let cancel = Arc::new(CancelToken::new());
    let shared = Arc::new(Shared {
        #[cfg(test)]
        spill_fail_at: seams.spill_fail_at,
        #[cfg(test)]
        spill_adds: std::sync::atomic::AtomicUsize::new(0),
        merged: Mutex::new(if stream {
            #[cfg(test)]
            let chunk_bytes = seams.chunk_bytes.unwrap_or(super::line_spill::CHUNK_BYTES);
            #[cfg(not(test))]
            let chunk_bytes = super::line_spill::CHUNK_BYTES;
            Merged::Spill(
                super::line_spill::LineSpill::new(path, chunk_bytes)
                    .map_err(|e| ExportError::Io(format!("{}: {e}", path.display())))?,
                0,
            )
        } else {
            Merged::Map(HashMap::new())
        }),
        acc: Mutex::new(Acc::default()),
        first: Mutex::new(None),
        faults: Mutex::new(FaultSet::default()),
        cancel: Arc::clone(&cancel),
        #[cfg(test)]
        completions: std::sync::atomic::AtomicUsize::new(0),
    });
    let flush_entries = cc.flush_entries;

    let on_must: Arc<dyn Fn(&mut Must) + Send + Sync> = {
        let config = config.clone();
        let visible = cc.visible.clone();
        let names = names.clone();
        let roles = roles.clone();
        let shared = Arc::clone(&shared);
        Arc::new(move |must: &mut Must| {
            WORKER.with(|w| {
                *w.borrow_mut() = Some(Worker {
                    lines: HashMap::new(),
                    flushed: (0, 0, 0),
                    acc: Acc::default(),
                })
            });
            let mut ctx = ConfCtx::gate_disabled(
                config.clone(),
                visible.clone(),
                ConfMode::EnumeratePartitioned,
            );
            let visible = visible.clone();
            let names = names.clone();
            let roles = roles.clone();
            let shared = Arc::clone(&shared);
            let audit = config.graph_audit.clone();
            ctx.set_sink(Box::new(move |g, _state| {
                if shared.cancel.is_cancelled() {
                    return SinkVerdict::Stop;
                }
                #[cfg(test)]
                if let Some(n) = seams.cancel_at {
                    use std::sync::atomic::Ordering;
                    if shared.completions.fetch_add(1, Ordering::SeqCst) + 1 >= n {
                        shared.cancel.cancel();
                        return SinkVerdict::Stop;
                    }
                }
                let (events, messages) = Shape::graph_counts(g);
                let blocked = g.check_blocked().is_some();
                let t = Instant::now();
                if let Err(e) = super::interchange::check_roles_graph(g, &visible, &roles) {
                    shared.refuse(e);
                    return SinkVerdict::Stop;
                }
                // B9: as the sequential export counts them (`assert_threads`), before the line:
                // a completion whose line has a fault still counts its failed assertions, which
                // decide `SpecErrors` before any fault is reported.
                let (other, in_main) = super::interchange::assert_threads(g);
                WORKER.with(|w| {
                    let mut w = w.borrow_mut();
                    let w = w.as_mut().expect("conformance: export-p's worker is set");
                    w.acc.assertions += usize::from(other && !in_main);
                    w.acc.main_asserts += usize::from(in_main);
                });
                let s = CompactSummary::at_completion(g, &visible, "specification");
                super::diag::at_completion(
                    g,
                    &visible,
                    Some(&|s: &CompactSummary, v: &[String]| {
                        let names = super::interchange::checked_names(v).ok()?;
                        line_of_graph(g, s, &names, v, &roles, &mut FaultSet::default())
                    }),
                );
                let mut found = FaultSet::default();
                let line = line_of_graph(g, &s, &names, &visible, &roles, &mut found);
                shared.fault(found);
                // A line with a fault is not written; the run goes on, as the
                // sequential export's does.
                let Some(line) = line else {
                    return SinkVerdict::Continue;
                };
                WORKER.with(|w| {
                    let mut w = w.borrow_mut();
                    let w = w.as_mut().expect("conformance: export-p's worker is set");
                    let counts = Shape::summary_counts(&s.sig, &s.ord, &names, line.len());
                    let mut collision = None;
                    match w.lines.entry(line) {
                        Entry::Vacant(e) => {
                            e.insert(Record { hash: s.hash });
                        }
                        Entry::Occupied(e) => {
                            if e.get().hash != s.hash {
                                collision = Some(e.key().clone());
                            }
                        }
                    }
                    if let Some(line) = collision.take() {
                        let mut f = FaultSet::default();
                        f.add_collision(line);
                        shared.fault(f);
                    }
                    w.acc.summarise += t.elapsed();
                    w.acc.graphs += 1;
                    if blocked {
                        w.acc.blocked += 1;
                    } else {
                        w.acc.complete += 1;
                    }
                    w.acc.shape.add_graph_counts(events, messages);
                    super::graph_audit::record(&audit, g, &visible);
                    let (v, b, m, p) = counts;
                    w.acc.shape.add_summary_counts(v, b, m, p);
                    if w.lines.len() >= flush_entries {
                        w.acc.max_worker_lines = w.acc.max_worker_lines.max(w.lines.len());
                        shared.flush(std::mem::take(&mut w.lines));
                    }
                    SinkVerdict::Continue
                })
            }));
            must.enable_conformance_partitioned(ctx);
        })
    };
    let on_task_end: Arc<dyn Fn(&mut Must) + Send + Sync> = {
        let shared = Arc::clone(&shared);
        Arc::new(move |must: &mut Must| {
            WORKER.with(|w| {
                let mut w = w.borrow_mut();
                let w = w
                    .as_mut()
                    .expect("conformance: export-p's worker is set at task end");
                w.acc.max_worker_lines = w.acc.max_worker_lines.max(w.lines.len());
                shared.flush(std::mem::take(&mut w.lines));
                let ctx = must
                    .conf_ctx()
                    .expect("conformance: export-p's task context is set before its flush");
                let executions = ctx.counters().executions;
                let errors = ctx.collect_errors().len();
                let diagnostics = ctx.diagnostics();
                let (fe, fr, fd) = w.flushed;
                w.flushed = (executions, errors, diagnostics.len());
                let invisible = diagnostics[fd..]
                    .iter()
                    .filter(|d| d.reason == DiagnosticReason::InvisibleThread)
                    .count();
                let mut acc = std::mem::take(&mut w.acc);
                acc.executions = executions - fe;
                acc.errors = errors - fr + invisible;
                shared
                    .acc
                    .lock()
                    .expect("conformance: export-p's accumulator")
                    .add(acc);
            });
        })
    };
    let hooks = PartitionHooks {
        on_must,
        on_task_end,
        cancel,
    };

    let run_started = Instant::now();
    // Returns only when every task ran its queue to the end, or returned at its
    // poll after the cancel; a panic is re-raised by the runner after cleanup.
    let take_on_unwind = TakeMergedOnDrop(Arc::clone(&shared));
    let run = verify_partitioned_rayon_with(config, program, hooks);
    // Taken out at once, so that on every return below the spill (`--stream`) is dropped here, its
    // chunk directory removed before this call returns: the pool's cached `Must`s keep `shared`
    // alive on their own time, and a late drop would remove a later run's directory of the same name.
    let merged = std::mem::replace(
        &mut *shared.merged.lock().expect("conformance: export-p's lines"),
        Merged::Map(HashMap::new()),
    );
    // Only after the take: the guard then empties an already empty map.
    drop(take_on_unwind);
    if let Some(reason) = run.stats.threshold {
        return Err(ExportError::Threshold(reason));
    }
    let explore_ms = run_started.elapsed().as_millis();

    // Taken out under the locks, not unwrapped: the pool's threads drop their
    // cached `Must`s, whose sinks hold the `Arc`, on their own time.
    let refusal = shared
        .first
        .lock()
        .expect("conformance: export-p's refusal")
        .take();
    if let Some(e) = refusal {
        return Err(e);
    }
    let acc = std::mem::take(
        &mut *shared
            .acc
            .lock()
            .expect("conformance: export-p's accumulator"),
    );
    // B9: under `--assertions-as-err` only a failed assertion in main refuses the run.
    if acc.errors > 0 && (!cc.config.assertions_as_err || acc.main_asserts > 0) {
        return Err(ExportError::SpecErrors(acc.errors));
    }
    if shared.cancel.is_cancelled() {
        return Err(ExportError::NotExhausted("cancelled".to_string()));
    }
    // The run's least fault by the sequential export's precedence for the mode, after
    // the run's own refusals, as the sequential export reports them.
    let faults = std::mem::take(
        &mut *shared
            .faults
            .lock()
            .expect("conformance: export-p's faults"),
    );
    if let Some(e) = faults.resolve(stream) {
        return Err(e);
    }
    let merged = match merged {
        Merged::Map(m) => m,
        Merged::Spill(sp, merged_bytes) => {
            let export_started = Instant::now();
            let text = header_line(header, &names, &roles, model);
            #[cfg(test)]
            let (spill_peak_bytes, spill_chunks) = (sp.peak_bytes, sp.chunks_written);
            let count = sp.finish(path, &text).map_err(ExportError::Io)?;
            let export_ms = export_started.elapsed().as_millis();
            return Ok(ExportPRun {
                stats: ExportStats {
                    lines: count,
                    orders_held: count,
                    spec_graphs: acc.graphs,
                    executions: acc.executions,
                    explore_ms,
                    summarise_ms: acc.summarise.as_millis(),
                    export_ms,
                    graphs_complete: acc.complete,
                    graphs_blocked: acc.blocked,
                    shape: acc.shape,
                    assertions: acc.assertions,
                },
                max_worker_lines: acc.max_worker_lines,
                merged_bytes,
                #[cfg(test)]
                spill_peak_bytes,
                #[cfg(test)]
                spill_chunks,
            });
        }
    };

    let export_started = Instant::now();
    let mut lines: Vec<(String, Record)> = merged.into_iter().collect();
    lines.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let count = lines.len();
    let merged_bytes = lines.iter().map(|(l, _)| l.len()).sum();
    let shape = acc.shape;
    let text = header_line(header, &names, &roles, model);
    write_lines(
        path,
        &text,
        lines.into_iter().map(|(line, _)| line),
    )?;
    let export_ms = export_started.elapsed().as_millis();
    Ok(ExportPRun {
        stats: ExportStats {
            lines: count,
            orders_held: count,
            spec_graphs: acc.graphs,
            executions: acc.executions,
            explore_ms,
            summarise_ms: acc.summarise.as_millis(),
            export_ms,
            graphs_complete: acc.complete,
            graphs_blocked: acc.blocked,
            shape,
            assertions: acc.assertions,
        },
        max_worker_lines: acc.max_worker_lines,
        merged_bytes,
        #[cfg(test)]
        spill_peak_bytes: 0,
        #[cfg(test)]
        spill_chunks: 0,
    })
}
