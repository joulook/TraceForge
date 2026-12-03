//! `conf-join spec.jsonl impl.jsonl`: joins two summary files (the format of
//! daavar's `format/SUMMARY-FORMAT.md`) — every implementation line against the
//! specification's on TraceForge's `Set` index — and prints the verdict and the
//! uncovered lines. Exit 0 conforms or no verdict, 1 violation, 2 refused input
//! (the reason on stderr). After the report, or after a refusal, the measurement
//! block on stdout. `--merge` reads the two files as sorted streams. `--decide`
//! classifies each uncovered line as a violation (with a witness), a false alarm
//! or unresolved; the verdict and exit code stay the join's. `--witness-dir D` writes the witness graphs of the
//! uncovered lines, looked up in the exports' graph stores (`--impl-graphs P`, `--spec-graphs Q`,
//! by default `<file>.graphs.jsonl`), at most `--witness-limit N|all` of them (default 20), with
//! up to `--witness-nearest N` nearest specification graphs each (default 3).
//! Before any join, the pairing check (`traceforge::conformance::check_pairing`)
//! verifies the restrictions a meaningful comparison needs; a failure refuses the
//! join (exit 2, the failed checks on stderr) unless `--no-pairing-check`.
//! `--check-pairing` runs only that check and prints its result on stdout.
//! Either file may be gzip-compressed: it is detected by its first two bytes and
//! read decompressed (`N2`); a truncated or corrupt stream is refused (exit 2).
//! `--cover NAME=PRED` (repeatable): after the report, the
//! reverse join of the specification's lines in that slice against the implementation, one line
//! `cover NAME: slice=N covered=C uncovered=U reached=yes|no` each, before the measurement block;
//! `--require NAME` makes `reached=no` exit 1. The cover join always reads both files as sorted
//! streams (as `--merge`), whatever the main join's mode. The slice language:
//! `traceforge::conformance::slice`.

use std::path::Path;
use std::process::ExitCode;

/// `--help`: the options, all stable.
const HELP: &str = "\
conf-join: join two summary files and report the implementation's uncovered lines.

usage: conf-join [--merge] [--decide [--decide-budget N]] [--no-pairing-check]
                 [--witness-dir D [--impl-graphs P] [--spec-graphs Q] [--witness-limit N|all]
                  [--witness-nearest N]]
                 [--cover NAME=PRED]... [--require NAME]... [--residual-out FILE]
                 spec.jsonl impl.jsonl
       conf-join --check-pairing [--merge] [--decide] spec.jsonl impl.jsonl

  --merge               read both files as sorted streams (bounded memory)
  --decide              classify each uncovered line: violation, false alarm or unresolved
  --decide-budget N     search states per line for --decide (default 10000000; implies --decide)
  --witness-dir D       write the witness graph of each uncovered line to D (D new or empty),
                        looked up in the exports' graph stores
  --impl-graphs P       the implementation's store (default: impl.jsonl.graphs.jsonl)
  --spec-graphs Q       the specification's store (default: spec.jsonl.graphs.jsonl)
  --witness-limit N|all at most N graphs (default 20)
  --witness-nearest N   at most N nearest specification graphs per line (default 3);
                        only with --decide, for the lines it finds no match for
  --cover NAME=PRED     after the report, join the specification's lines in slice PRED
                        against the implementation (the reverse direction) and print
                        `cover NAME: slice=N covered=C uncovered=U reached=yes|no`;
                        repeatable; it reads both files as sorted streams (as --merge),
                        whatever the main join's mode. PRED: CLAUSE [&& CLAUSE]..., a CLAUSE `ROLE: has P`,
                        `ROLE: no P`, `ROLE: P then P`, `ROLE: P then no P` or
                        `ROLE: P step P` (sends after the first P up to the next receive);
                        P `s TAG` or `r TAG`, or with fields `TAG(F, ..)`, F `_`, an
                        integer, a string in double quotes, true, false, null, `NAME` or `NAME(F, ..)`
  --require NAME        exit 1 when the slice NAME is not reached (a declared --cover)
  --residual-out FILE   also write the uncovered lines as JSON lines (format conf-join-residual,
                        version 1: a header, one record per uncovered line, the verdict and counts)
  --no-pairing-check    skip the pairing check that runs before every join
  --check-pairing       run only the pairing check and print one line per failed or
                        warned check, with its contract row (C2, C3, C4, C6, C10, C13,
                        C13u, C18), then `pairing: ok` or `pairing: failed (K checks)`

Either file may be gzip-compressed (as `export --out FILE.gz` writes it): a file whose first
two bytes are the gzip magic (1f 8b) is read decompressed, whatever its name; a truncated or
corrupt compressed file is refused.

Exit codes: 0 conforms (or no verdict), 1 a violation, 2 refused input or a failed
pairing check. --check-pairing: 0 passed, 2 failed or unreadable input.
";

fn main() -> ExitCode {
    let started = std::time::Instant::now();
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if matches!(args.as_slice(), [a] if a == "--help" || a == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    // `--check-pairing` runs only the pairing check; `--no-pairing-check`
    // skips it before the join.
    let check_only = args.iter().position(|a| a == "--check-pairing").map(|i| args.remove(i)).is_some();
    let no_check = args.iter().position(|a| a == "--no-pairing-check").map(|i| args.remove(i)).is_some();
    // `--merge` reads the two files as sorted streams.
    let merge = args.iter().position(|a| a == "--merge").map(|i| args.remove(i)).is_some();
    // `--decide` classifies every uncovered line; `--decide-budget N`
    // bounds the search states per line (implies `--decide`).
    let mut decide = args.iter().position(|a| a == "--decide").map(|i| args.remove(i)).is_some();
    let mut budget = traceforge::conformance::DEFAULT_DECIDE_BUDGET;
    let mut budget_given = false;
    if let Some(i) = args.iter().position(|a| a == "--decide-budget") {
        budget_given = true;
        args.remove(i);
        match (i < args.len()).then(|| args.remove(i).parse::<u64>()) {
            Some(Ok(n)) => budget = n,
            _ => {
                eprintln!("conf-join: --decide-budget takes a non-negative integer");
                return ExitCode::from(2);
            }
        }
        decide = true;
    }
    // `--cover NAME=PRED` and `--require NAME`, each repeatable.
    let mut covers: Vec<traceforge::conformance::slice::Slice> = Vec::new();
    let mut required: Vec<String> = Vec::new();
    while let Some(i) = args.iter().position(|a| a == "--cover" || a == "--require") {
        let flag = args.remove(i);
        if i >= args.len() {
            eprintln!("conf-join: {flag} takes a value");
            return ExitCode::from(2);
        }
        let v = args.remove(i);
        if flag == "--cover" {
            match traceforge::conformance::slice::Slice::parse(&v) {
                Ok(sl) if covers.iter().any(|c| c.name == sl.name) => {
                    eprintln!("conf-join: --cover: the slice `{}` is named twice", sl.name);
                    return ExitCode::from(2);
                }
                Ok(sl) => covers.push(sl),
                Err(e) => {
                    eprintln!("conf-join: --cover: {e}");
                    return ExitCode::from(2);
                }
            }
        } else {
            required.push(v);
        }
    }
    if let Some(r) = required
        .iter()
        .find(|r| !covers.iter().any(|c| &c.name == *r))
    {
        eprintln!("conf-join: --require {r}: no --cover names it");
        return ExitCode::from(2);
    }
    // `--residual-out FILE`.
    let residual_out = match args.iter().position(|a| a == "--residual-out") {
        None => None,
        Some(i) if i + 1 < args.len() => {
            args.remove(i);
            Some(std::path::PathBuf::from(args.remove(i)))
        }
        Some(_) => {
            eprintln!("conf-join: --residual-out takes a value");
            return ExitCode::from(2);
        }
    };
    // `--witness-dir D` and its options (each takes one value).
    let mut take = |flag: &str| -> Result<Option<String>, String> {
        match args.iter().position(|a| a == flag) {
            None => Ok(None),
            Some(i) if i + 1 < args.len() => {
                args.remove(i);
                Ok(Some(args.remove(i)))
            }
            Some(_) => Err(format!("conf-join: {flag} takes a value")),
        }
    };
    let witness = (|| -> Result<Option<traceforge::conformance::WitnessJoinOpts>, String> {
        let dir = take("--witness-dir")?;
        let impl_graphs = take("--impl-graphs")?;
        let spec_graphs = take("--spec-graphs")?;
        let limit = take("--witness-limit")?;
        let nearest = take("--witness-nearest")?;
        let Some(dir) = dir else {
            if impl_graphs.is_some() || spec_graphs.is_some() || limit.is_some() || nearest.is_some() {
                return Err("conf-join: the witness options need --witness-dir".to_owned());
            }
            return Ok(None);
        };
        let mut o = traceforge::conformance::WitnessJoinOpts::new(dir.into());
        o.impl_graphs = impl_graphs.map(Into::into);
        o.spec_graphs = spec_graphs.map(Into::into);
        o.merge = merge;
        if let Some(l) = limit {
            o.limit = match l.as_str() {
                "all" => None,
                n => Some(n.parse().map_err(|_| "conf-join: --witness-limit takes N or all".to_owned())?),
            };
        }
        if let Some(n) = nearest {
            o.nearest = n.parse().map_err(|_| "conf-join: --witness-nearest takes N".to_owned())?;
        }
        Ok(Some(o))
    })();
    let witness = match witness {
        Ok(w) => w,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let [spec, imp] = args.as_slice() else {
        // The usage line is unchanged; the witness options are listed in this file's header.
        eprintln!(
            "usage: conf-join [--merge] [--decide [--decide-budget N]] spec.jsonl impl.jsonl"
        );
        return ExitCode::from(2);
    };
    let (spec, imp) = (Path::new(spec), Path::new(imp));
    let pairing_opts = traceforge::conformance::PairingOpts { merge, decide };
    if check_only {
        if no_check
            || budget_given
            || witness.is_some()
            || !covers.is_empty()
            || residual_out.is_some()
        {
            eprintln!("conf-join: --check-pairing takes only --merge and --decide");
            return ExitCode::from(2);
        }
        return match traceforge::conformance::check_pairing(spec, imp, pairing_opts) {
            Ok(r) => {
                print!("{}", r.render());
                ExitCode::from(if r.passed() { 0 } else { 2 })
            }
            Err(e) => {
                eprintln!("conf-join: refused: {e}");
                ExitCode::from(2)
            }
        };
    }
    // The residual file may not be an input (also through a link) or lie in the
    // witness directory; checked before the join, so nothing is read and then overwritten.
    if let Some(path) = &residual_out {
        if let Err(e) =
            residual_collision(path, spec, imp, witness.as_ref().map(|o| o.dir.as_path()))
        {
            eprintln!("conf-join: refused: --residual-out {}: {e}", path.display());
            print!(
                "{}",
                traceforge::conformance::JoinReport::refused_measurements(
                    started.elapsed().as_millis()
                )
            );
            return ExitCode::from(2);
        }
    }
    // The pairing check, before anything is compared: failures refuse the join,
    // warnings go to stderr. Without `decide`: Decide itself refuses a count
    // above 65535 in a line it classifies, so that warning would only repeat it.
    // `CJ-MEM` (a): the check's reading of the two files, reused by the join.
    let mut pre: Option<traceforge::conformance::PreRead> = None;
    if !no_check {
        let opts = traceforge::conformance::PairingOpts { decide: false, ..pairing_opts };
        match traceforge::conformance::check_pairing_keep(spec, imp, opts, true) {
            Ok((r, p)) if r.passed() => {
                pre = p;
                for w in &r.warnings {
                    eprintln!("conf-join: pairing: warning: {}: {}", w.row, w.what);
                }
            }
            Ok((r, _)) => {
                for f in &r.failures {
                    eprintln!("conf-join: pairing: {}: {}", f.row, f.what);
                }
                eprintln!(
                    "conf-join: refused: the pairing check failed ({} checks; --no-pairing-check skips it)",
                    r.failures.len()
                );
                print!(
                    "{}",
                    traceforge::conformance::JoinReport::refused_measurements(started.elapsed().as_millis())
                );
                return ExitCode::from(2);
            }
            Err(e) => {
                eprintln!("conf-join: refused: {e}");
                print!(
                    "{}",
                    traceforge::conformance::JoinReport::refused_measurements(started.elapsed().as_millis())
                );
                return ExitCode::from(2);
            }
        }
    }
    // The witness directory must not exist or be empty: checked before the join runs.
    if let Some(o) = &witness {
        if let Err(e) = traceforge::conformance::check_witness_dir(&o.dir) {
            eprintln!("conf-join: refused: {e}");
            print!(
                "{}",
                traceforge::conformance::JoinReport::refused_measurements(started.elapsed().as_millis())
            );
            return ExitCode::from(2);
        }
    }
    let joined = match (merge, decide) {
        (true, false) => traceforge::conformance::conf_join_merge(spec, imp),
        (false, false) => traceforge::conformance::conf_join_pre(spec, imp, None, pre),
        (true, true) => traceforge::conformance::conf_join_merge_decide(spec, imp, budget),
        (false, true) => traceforge::conformance::conf_join_pre(spec, imp, Some(budget), pre),
    };
    // `--witness-dir`: the graphs, after the join; an unusable store refuses the run.
    let joined = match (joined, &witness) {
        (Ok(mut report), Some(o)) => {
            traceforge::conformance::write_join_witnesses(&mut report, spec, imp, o).map(|()| report)
        }
        (r, _) => r,
    };
    match joined {
        Ok(report) => {
            if let Some(note) = report.merge_note() {
                eprintln!("conf-join: {note}");
            }
            // The residual file is written to a temporary file beside it before the
            // text report, and renamed into place only when the run ends unrefused; a refused run
            // leaves the destination as it was. A write error refuses the run.
            let staged = residual_out.as_ref().map(|p| staging_path(p));
            let mut staging = Staging(None);
            if let (Some(path), Some(tmp)) = (&residual_out, &staged) {
                // Created exclusively: an existing file at the staging path (or a link there) is never
                // written through or removed.
                let created = std::fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(tmp);
                let written = match created {
                    Err(e) => Err(format!("creating the staging file {}: {e}", tmp.display())),
                    Ok(f) => {
                        staging.0 = Some(tmp.clone());
                        report
                            .write_residual(std::io::BufWriter::new(f), merge)
                            .map_err(|e| {
                                let mut m = e.to_string();
                                if let Some(c) = staging.remove() {
                                    m.push_str(&format!("; {c}"));
                                }
                                m
                            })
                    }
                };
                if let Err(e) = written {
                    eprintln!("conf-join: refused: --residual-out {}: {e}", path.display());
                    print!("{}", report.measurements(started.elapsed().as_millis()));
                    return ExitCode::from(2);
                }
            }
            // Streamed, never held whole; a write error panics as `print!` did.
            report
                .print_to(std::io::stdout().lock())
                .unwrap_or_else(|e| panic!("failed printing to stdout: {e}"));
            // The coverage slices, after the report, before the measurements.
            let mut code = report.exit_code();
            for c in &covers {
                match traceforge::conformance::conf_join_cover(spec, imp, c) {
                    Ok(r) => {
                        println!(
                            "cover {}: slice={} covered={} uncovered={} reached={}",
                            r.name,
                            r.slice,
                            r.covered(),
                            r.uncovered,
                            if r.reached() { "yes" } else { "no" }
                        );
                        if !r.reached() && required.contains(&r.name) && code == 0 {
                            code = 1;
                        }
                    }
                    Err(e) => {
                        eprintln!("conf-join: refused: --cover {}: {e}", c.name);
                        // A refused run publishes no residual file.
                        if let Some(c) = staging.remove() {
                            eprintln!("conf-join: --residual-out: {c}");
                        }
                        print!("{}", report.measurements(started.elapsed().as_millis()));
                        return ExitCode::from(2);
                    }
                }
            }
            if let (Some(path), Some(tmp)) = (&residual_out, &staged) {
                if let Err(e) = std::fs::rename(tmp, path) {
                    let mut m = e.to_string();
                    if let Some(c) = staging.remove() {
                        m.push_str(&format!("; {c}"));
                    }
                    eprintln!("conf-join: refused: --residual-out {}: {m}", path.display());
                    print!("{}", report.measurements(started.elapsed().as_millis()));
                    return ExitCode::from(2);
                }
                // Published: nothing left to remove.
                staging.0 = None;
            }
            print!("{}", report.measurements(started.elapsed().as_millis()));
            ExitCode::from(code)
        }
        Err(e) => {
            eprintln!("conf-join: refused: {e}");
            print!(
                "{}",
                traceforge::conformance::JoinReport::refused_measurements(
                    started.elapsed().as_millis()
                )
            );
            ExitCode::from(2)
        }
    }
}

/// The temporary file the residual is written to before it is renamed into place
/// (beside the destination, so the rename stays on one file system).
fn staging_path(path: &Path) -> std::path::PathBuf {
    let mut name = path
        .file_name()
        .map(|n| n.to_os_string())
        .unwrap_or_default();
    name.push(format!(".conf-join-{}.tmp", std::process::id()));
    path.with_file_name(name)
}

/// The staging file this run created and has not published. It is removed when
/// the guard is dropped, so an exit the explicit branches do not cover (a panic on a failed write
/// to standard output, unwinding) leaves no staging file either.
struct Staging(Option<std::path::PathBuf>);

impl Staging {
    /// Removes the staging file now; the error, as text, when that fails.
    fn remove(&mut self) -> Option<String> {
        let tmp = self.0.take()?;
        std::fs::remove_file(&tmp)
            .err()
            .map(|c| format!("removing the staging file {}: {c}", tmp.display()))
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        let _ = self.remove();
    }
}

/// `p` (absolute) resolved component by component. While the path so far exists
/// it is canonicalized (links followed, `..` through the file system). A component that is a link
/// whose target does not exist (a dangling link) is replaced by its target, resolved the same way
/// relative to the link's directory (at most 40 such links in a chain). From the first missing
/// component on, `.` is dropped and `..` removes the previous component, after which existence is
/// checked again.
fn resolve_path(p: &Path, depth: u32) -> std::path::PathBuf {
    use std::path::Component;
    let mut out = std::path::PathBuf::new();
    let mut exists = true;
    for c in p.components() {
        match c {
            Component::Prefix(_) | Component::RootDir => out.push(c.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir if !exists => {
                // Back over a missing component: the prefix left is the resolved one.
                out.pop();
                exists = out.exists();
            }
            _ => {
                out.push(c.as_os_str());
                if exists {
                    match std::fs::canonicalize(&out) {
                        Ok(r) => out = r,
                        Err(_) => match std::fs::read_link(&out) {
                            Ok(target) if depth < 40 => {
                                let dir = out.parent().map(Path::to_path_buf).unwrap_or_default();
                                out = resolve_path(&dir.join(target), depth + 1);
                                exists = out.exists();
                            }
                            _ => exists = false,
                        },
                    }
                }
            }
        }
    }
    out
}

/// Refuses a residual destination that is one of the inputs (by path after
/// resolving links, or by device and inode for a hard link) or lies inside the witness directory.
fn residual_collision(
    path: &Path,
    spec: &Path,
    imp: &Path,
    witness_dir: Option<&Path>,
) -> Result<(), String> {
    // The path made absolute against the working directory, then resolved (`resolve_path`).
    let absolute = |p: &Path| -> std::path::PathBuf {
        let full = if p.is_absolute() {
            p.to_path_buf()
        } else {
            std::env::current_dir()
                .map(|d| d.join(p))
                .unwrap_or_else(|_| p.to_path_buf())
        };
        resolve_path(&full, 0)
    };
    if path.is_dir() {
        return Err("it is a directory".to_owned());
    }
    let dest = absolute(path);
    for (what, input) in [("the specification", spec), ("the implementation", imp)] {
        if absolute(input) == dest {
            return Err(format!("it is {what} file"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            if let (Ok(a), Ok(b)) = (std::fs::metadata(path), std::fs::metadata(input)) {
                if a.dev() == b.dev() && a.ino() == b.ino() {
                    return Err(format!("it is {what} file (a hard link)"));
                }
            }
        }
    }
    if let Some(dir) = witness_dir {
        if dest.starts_with(absolute(dir)) {
            return Err("it lies inside the --witness-dir directory".to_owned());
        }
    }
    Ok(())
}
