//! `cargo xtask bench ...`: the measuring tools of the A/B benchmark
//! (.github/workflows/ab-bench.yml) and of the Mathlib benchmark
//! (.github/workflows/mathlib-bench.yml).
//!
//!   ab-probe META      prepare a runner for ab-run and say what it is
//!   ab-run OUT.tsv     A/B/B/A or B/A/A/B quadruples of two nitrolean builds
//!   probe CHOICE       how instructions can be counted on this machine
//!   measure NAME OUT.tsv CMD   one checker run, measured as the arena does
//!   report RESULTS.tsv the medians and ratios of measure's rows
//!   profile OUT.md RAW where the cycles go, for nitrolean and gruszka
//!
//! `ab-probe` installs perf and GNU time, lowers perf_event_paranoid and
//! tries `perf stat` with instructions:u and instructions on a small
//! command. It writes `KEY=value` lines to META (CPU, ARCH, EVENTS: the
//! events perf can count here, comma-separated, empty without counters;
//! COUNTERS: yes or no-counters; VCPUS; HYPERVISOR) and prints a one-line
//! description.
//!
//! `ab-run` runs base (A) and candidate (B) in interleaved quadruples and
//! appends one row per run to OUT.tsv. Each run is `nitrolean check -j T
//! FLAGS EXPORT` under GNU time (wall, user and system CPU time, peak RSS)
//! and, where the machine has counters, under `perf stat -e EVENTS`. The
//! export is read through once before every run so that each starts with it
//! in the page cache. A run's output is its exit status, standard output
//! and standard error; the row holds its SHA-256, which must be the same for
//! A and B.
//!
//! `probe` installs perf and valgrind, lowers perf_event_paranoid, and tries
//! perf stat -e instructions, then instructions:u, then valgrind's
//! cachegrind, on a small command. It prints a Markdown report and writes
//! the first counter that gave a count (perf, perf-u, cachegrind or none)
//! to CHOICE.
//!
//! Both probes bound each `sudo`, `apt-get`, `perf` and cachegrind command
//! with a timeout; one that runs out of time counts as failed, so a machine
//! where it hangs is described as having no counters.
//!
//! `measure` runs CMD as `sh -c CMD` and measures instructions (all threads
//! and children), wall time, user and system CPU time and peak RSS (GNU
//! time's %M). The counter: perf (perf stat -e instructions, around the
//! timed run, as the arena), perf-u (instructions:u), cachegrind (a second,
//! untimed run under valgrind's cachegrind, some 30 to 70 times slower) or
//! none. If perf stat cannot count (the command did not run), the run is
//! timed again without it and gets no count; a note goes to the notes file
//! if one is given. It appends one row to OUT.tsv (header written if new):
//! name, round, exit status, verdict, wall s, user s, sys s, CPU s, peak RSS
//! MiB, billions of instructions, counter, last line of output.
//!
//! `report` prints, per run, the median of each measure over the rounds,
//! then the ratios of the medians, nitrolean / nano-lean and nitrolean /
//! gruszka, for the pairs that run the same number of threads, then every
//! row. Exits 1 if any run did not accept.

use std::collections::HashMap;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use clap::{Args, Subcommand};
use regex::Regex;

use crate::util::{exit_with, sha256_hex};

#[derive(Subcommand)]
pub enum Cmd {
    /// Prepare a runner for ab-run and write what it is to META.
    AbProbe {
        /// Where the machine's description goes (KEY=value lines).
        meta: PathBuf,
    },
    /// Run A and B in interleaved quadruples and append the rows to OUT.tsv.
    AbRun(AbRunArgs),
    /// Find out how instructions can be counted here (Markdown on stdout).
    Probe {
        /// Where the counter picked goes (perf, perf-u, cachegrind or none).
        choice: PathBuf,
    },
    /// Measure one checker run and append its row to OUT.tsv.
    Measure(MeasureArgs),
    /// Summarize measure's rows in Markdown; exits 1 if a run did not accept.
    Report {
        /// The rows.
        tsv: PathBuf,
    },
    /// Profile nitrolean and gruszka with perf stat and perf record.
    Profile(ProfileArgs),
}

#[derive(Args)]
pub struct AbRunArgs {
    /// The rows are appended here (header written if new).
    pub out: PathBuf,
    /// The base binary.
    #[arg(long, env = "A_BIN")]
    pub a_bin: PathBuf,
    /// The candidate binary.
    #[arg(long, env = "B_BIN")]
    pub b_bin: PathBuf,
    /// Extra `nitrolean check` flags for A, split on whitespace.
    #[arg(long, env = "A_FLAGS", default_value = "", allow_hyphen_values = true)]
    pub a_flags: String,
    /// Extra `nitrolean check` flags for B, split on whitespace.
    #[arg(long, env = "B_FLAGS", default_value = "", allow_hyphen_values = true)]
    pub b_flags: String,
    /// Export names, space-separated; each is EXPORTS/NAME.ndjson.
    #[arg(long, env = "SLICES")]
    pub slices: String,
    /// The directory of the exports.
    #[arg(long, env = "EXPORTS")]
    pub exports: PathBuf,
    /// Thread counts, space-separated (passed as -j).
    #[arg(long, env = "THREADS")]
    pub threads: String,
    /// Quadruples per slice and thread count.
    #[arg(long, env = "REPS")]
    pub reps: u32,
    /// ABBA or BAAB: the order of each quadruple.
    #[arg(long, env = "ORDER", default_value = "ABBA")]
    pub order: String,
    /// The file ab-probe wrote.
    #[arg(long, env = "META")]
    pub meta: PathBuf,
    /// This job's index, for the rows.
    #[arg(long, env = "JOB")]
    pub job: String,
}

#[derive(Args)]
pub struct MeasureArgs {
    /// The run's name.
    pub name: String,
    /// The rows are appended here (header written if new).
    pub out: PathBuf,
    /// The command, run as `sh -c CMD`.
    pub cmd: String,
    /// perf, perf-u, cachegrind or none.
    #[arg(long, env = "COUNTER", default_value = "none")]
    pub counter: String,
    /// The round, for the row.
    #[arg(long, env = "ROUND", default_value = "1")]
    pub round: String,
    /// Notes on runs without a count are appended here.
    #[arg(long, env = "COUNTER_NOTES")]
    pub notes: Option<PathBuf>,
}

#[derive(Args)]
pub struct ProfileArgs {
    /// The tables go here.
    pub out: PathBuf,
    /// The perf stat output and the reports go here.
    pub raw: PathBuf,
    /// The export.
    #[arg(long = "in", env = "IN")]
    pub input: PathBuf,
    /// The work directory, holding in.susz and gruszka/.
    #[arg(long, env = "W")]
    pub work: PathBuf,
    /// The nitrolean binary.
    #[arg(long, env = "NL")]
    pub nl: PathBuf,
}

pub fn main(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::AbProbe { meta } => ab_probe(&meta),
        Cmd::AbRun(a) => ab_run(&a),
        Cmd::Probe { choice } => {
            let md = probe(&choice)?;
            print!("{md}");
            Ok(())
        }
        Cmd::Measure(a) => {
            measure(&Measure {
                name: &a.name,
                out: &a.out,
                cmd: &a.cmd,
                counter: &a.counter,
                round: &a.round,
                notes: a.notes.as_deref(),
                dir: None,
                tmpdir: None,
            })?;
            Ok(())
        }
        Cmd::Report { tsv } => {
            let (md, bad) =
                report(&fs::read_to_string(&tsv).with_context(|| format!("{}", tsv.display()))?);
            print!("{md}");
            for b in &bad {
                eprintln!("{b}");
            }
            if bad.is_empty() {
                Ok(())
            } else {
                Err(exit_with(1, ""))
            }
        }
        Cmd::Profile(a) => crate::bench_profile::profile(&a.out, &a.raw, &a.input, &a.work, &a.nl),
    }
}

// ---------------------------------------------------------------------------
// Shared pieces.

/// A temporary directory, removed when dropped.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> Result<TempDir> {
        TempDir::new_in(&std::env::temp_dir(), tag)
    }

    pub fn new_in(parent: &Path, tag: &str) -> Result<TempDir> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.subsec_nanos())
            .unwrap_or(0);
        let p = parent.join(format!("{tag}{}{nanos:08x}", std::process::id()));
        fs::create_dir_all(&p).with_context(|| format!("{}: cannot create", p.display()))?;
        Ok(TempDir(p))
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The exit status as the shell's `$?`: the code, or 128 plus the signal.
pub fn shell_status(st: ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    st.code().unwrap_or_else(|| 128 + st.signal().unwrap_or(0))
}

/// `/usr/bin/time -f '%e %U %S %M' -o TIMEFILE -- ARGS...`
pub fn gnu_time(timefile: &Path, args: &[String]) -> Vec<String> {
    let mut v = vec![
        "/usr/bin/time".to_string(),
        "-f".into(),
        "%e %U %S %M".into(),
        "-o".into(),
        timefile.display().to_string(),
        "--".into(),
    ];
    v.extend(args.iter().cloned());
    v
}

fn time_re() -> Regex {
    Regex::new(r"^[0-9.]+ [0-9.]+ [0-9.]+ [0-9]+$").unwrap()
}

/// The last line of GNU time's output that holds the four numbers.
pub fn time_line(timefile: &Path) -> Option<[String; 4]> {
    let text = fs::read_to_string(timefile).ok()?;
    let re = time_re();
    let l = text.lines().rfind(|l| re.is_match(l))?;
    let f: Vec<&str> = l.split(' ').collect();
    Some([f[0].into(), f[1].into(), f[2].into(), f[3].into()])
}

/// The lines of perf stat's `-x,` output, split on commas.
pub fn perf_csv(path: &Path) -> Vec<Vec<String>> {
    let Ok(text) = fs::read_to_string(path) else {
        return Vec::new();
    };
    text.lines()
        .map(|l| l.split(',').map(String::from).collect())
        .collect()
}

/// Field `i` (1-based, as awk's `$i`) of a split line, or "".
pub fn fld(f: &[String], i: usize) -> &str {
    f.get(i - 1).map(String::as_str).unwrap_or("")
}

pub fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// At most the first `n` bytes of `s` (as `cut -c1-N`), on a char boundary.
pub fn cut(s: &str, n: usize) -> &str {
    if s.len() <= n {
        return s;
    }
    let mut i = n;
    while !s.is_char_boundary(i) {
        i -= 1;
    }
    &s[..i]
}

/// Whether a line is blank (`^\s*$`).
fn blank(l: &str) -> bool {
    l.trim().is_empty()
}

/// Standard output of a command run quietly ("" if it fails to start).
pub fn stdout_of(cmd: &mut Command) -> String {
    cmd.stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default()
}

/// How long the probes give `apt-get`, a `perf` or `sudo` command, and a
/// run under cachegrind. A machine where one of them hangs (a password
/// prompt, a stuck package lock, a perf that never returns) is then
/// described without counters instead of holding the job.
const APT_LIMIT: Duration = Duration::from_secs(300);
const SHORT_LIMIT: Duration = Duration::from_secs(30);
const PERF_LIMIT: Duration = Duration::from_secs(60);
const CACHEGRIND_LIMIT: Duration = Duration::from_secs(180);

/// Runs `c` in its own process group for at most `limit`: its status, or
/// `None` if it could not start or ran out of time. Out of time, its group
/// is asked to stop, then killed; a process that cannot be signalled (one
/// that `sudo` started as root) is left behind rather than waited for.
pub fn status_within(c: &mut Command, limit: Duration) -> Option<ExitStatus> {
    let mut child = c.process_group(0).spawn().ok()?;
    let pid = child.id() as i32;
    let t0 = Instant::now();
    while t0.elapsed() < limit {
        match child.try_wait() {
            Ok(Some(st)) => return Some(st),
            Ok(None) => std::thread::sleep(Duration::from_millis(50)),
            Err(_) => return None,
        }
    }
    for sig in [libc::SIGTERM, libc::SIGKILL] {
        // SAFETY: plain syscall.
        unsafe { libc::kill(-pid, sig) };
        let t1 = Instant::now();
        while t1.elapsed() < Duration::from_secs(2) {
            if !matches!(child.try_wait(), Ok(None)) {
                return None;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
    }
    None
}

/// As [`Command::output`], for at most `limit` (see [`status_within`]); the
/// output goes through files, so a full pipe cannot stall it.
pub fn output_within(c: &mut Command, limit: Duration) -> Option<std::process::Output> {
    let (o, e) = (
        crate::corpus::temp_path("out-", ""),
        crate::corpus::temp_path("err-", ""),
    );
    let st = match (fs::File::create(&o), fs::File::create(&e)) {
        (Ok(fo), Ok(fe)) => status_within(c.stdout(fo).stderr(fe), limit),
        _ => None,
    };
    let out = st.map(|status| std::process::Output {
        status,
        stdout: fs::read(&o).unwrap_or_default(),
        stderr: fs::read(&e).unwrap_or_default(),
    });
    let _ = fs::remove_file(&o);
    let _ = fs::remove_file(&e);
    out
}

/// [`stdout_of`] for at most `limit` ("" if it runs out of time).
fn stdout_within(cmd: &mut Command, limit: Duration) -> String {
    output_within(cmd.stdin(Stdio::null()), limit)
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default()
}

/// As `$(...)`: without its trailing newlines.
pub fn chomp(s: &str) -> &str {
    s.trim_end_matches('\n')
}

/// `lscpu | sed -n 's/^FIELD: *//p'`, the matches joined by newlines.
pub fn lscpu_field(field: &str) -> String {
    let out = stdout_of(&mut Command::new("lscpu"));
    let pre = format!("{field}:");
    let v: Vec<&str> = out
        .lines()
        .filter_map(|l| l.strip_prefix(&pre))
        .map(|r| r.trim_start_matches(' '))
        .collect();
    v.join("\n")
}

/// `uname -r`.
pub fn uname_r() -> String {
    chomp(&stdout_of(Command::new("uname").arg("-r"))).to_string()
}

/// `uname -m`.
pub fn uname_m() -> String {
    chomp(&stdout_of(Command::new("uname").arg("-m"))).to_string()
}

/// `nproc`.
pub fn nproc_s() -> String {
    chomp(&stdout_of(&mut Command::new("nproc"))).to_string()
}

/// `free -g | awk '/^Mem:/ {print $2}'`.
pub fn free_gb() -> String {
    let out = stdout_of(Command::new("free").arg("-g"));
    let v: Vec<&str> = out
        .lines()
        .filter(|l| l.starts_with("Mem:"))
        .filter_map(|l| l.split_whitespace().nth(1))
        .collect();
    v.join("\n")
}

/// `{ sudo apt-get update -q && sudo apt-get install -yq PKGS; } > LOG 2>&1
/// || { sudo apt-get install -yq FALLBACK >> LOG 2>&1 || true; }`, then
/// `sudo sysctl -q kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0`.
pub fn prepare_perf(pkgs: &[String], fallback: &[&str], log: &Path) {
    let open = |append: bool| {
        fs::OpenOptions::new()
            .create(true)
            .write(true)
            .append(append)
            .truncate(!append)
            .open(log)
            .ok()
    };
    let to_log = |c: &mut Command, append: bool| -> bool {
        let Some(f) = open(append) else { return false };
        let Ok(f2) = f.try_clone() else { return false };
        c.stdin(Stdio::null()).stdout(f).stderr(f2);
        status_within(c, APT_LIMIT).is_some_and(|s| s.success())
    };
    let ok = to_log(
        Command::new("sudo").args(["apt-get", "update", "-q"]),
        false,
    ) && to_log(
        Command::new("sudo")
            .args(["apt-get", "install", "-yq"])
            .args(pkgs),
        true,
    );
    if !ok {
        to_log(
            Command::new("sudo")
                .args(["apt-get", "install", "-yq"])
                .args(fallback),
            true,
        );
    }
    let _ = status_within(
        Command::new("sudo")
            .args([
                "sysctl",
                "-q",
                "kernel.perf_event_paranoid=-1",
                "kernel.kptr_restrict=0",
            ])
            .stdin(Stdio::null()),
        SHORT_LIMIT,
    );
}

/// A small command for the probes to count.
fn probe_work() -> Vec<String> {
    vec![
        "sh".into(),
        "-c".into(),
        "i=0; while [ $i -lt 100000 ]; do i=$((i+1)); done".into(),
    ]
}

/// Reads a file through (as `cat FILE > /dev/null`), so that it is in the
/// page cache.
pub fn warm(paths: &[&Path]) {
    let mut buf = vec![0u8; 1 << 20];
    for p in paths {
        if let Ok(mut f) = fs::File::open(p) {
            while matches!(f.read(&mut buf), Ok(n) if n > 0) {}
        }
    }
}

fn append_line(path: &Path, line: &str) -> Result<()> {
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .with_context(|| format!("{}: cannot open", path.display()))?;
    writeln!(f, "{line}")?;
    Ok(())
}

fn nonempty(p: &Path) -> bool {
    fs::metadata(p).map(|m| m.len() > 0).unwrap_or(false)
}

/// A command from an argument vector.
fn command(args: &[String]) -> Command {
    let mut c = Command::new(&args[0]);
    c.args(&args[1..]);
    c
}

/// Runs `args` with standard output and error into files (one file for
/// both if they are the same path); its status as `$?`.
fn run_to(
    args: &[String],
    stdout: &Path,
    stderr: &Path,
    dir: Option<&Path>,
    env: &[(&str, &str)],
) -> Result<i32> {
    let o = fs::File::create(stdout)?;
    let e = if stdout == stderr {
        o.try_clone()?
    } else {
        fs::File::create(stderr)?
    };
    let mut c = command(args);
    c.stdin(Stdio::null()).stdout(o).stderr(e);
    if let Some(d) = dir {
        c.current_dir(d);
    }
    for (k, v) in env {
        c.env(k, v);
    }
    match c.status() {
        Ok(st) => Ok(shell_status(st)),
        // As the shell says it, on standard error.
        Err(_) => {
            let mut e = fs::OpenOptions::new().append(true).open(stderr)?;
            writeln!(e, "{}: command not found", args[0])?;
            Ok(127)
        }
    }
}

// ---------------------------------------------------------------------------
// ab-probe

pub fn ab_probe(meta: &Path) -> Result<()> {
    let line = ab_probe_write(meta)?;
    println!("{line}");
    Ok(())
}

/// Writes META and returns the one-line description.
pub fn ab_probe_write(meta: &Path) -> Result<String> {
    let pkgs = vec![
        "time".to_string(),
        "linux-tools-common".into(),
        format!("linux-tools-{}", uname_r()),
    ];
    prepare_perf(
        &pkgs,
        &["time", "linux-tools-generic"],
        Path::new("/tmp/ab-probe-apt.log"),
    );
    let cpu = lscpu_field("Model name")
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let mut events = String::new();
    for ev in ["instructions:u", "instructions"] {
        let o = Path::new("/tmp/ab-probe-perf");
        let mut args: Vec<String> = [
            "perf",
            "stat",
            "-x,",
            "-e",
            ev,
            "-o",
            "/tmp/ab-probe-perf",
            "--",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        args.extend(probe_work());
        let ok = status_within(
            command(&args)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null()),
            PERF_LIMIT,
        )
        .is_some_and(|s| s.success());
        if ok
            && perf_csv(o)
                .iter()
                .any(|f| fld(f, 3) == ev && is_digits(fld(f, 1)))
        {
            if !events.is_empty() {
                events.push(',');
            }
            events.push_str(ev);
        }
    }
    let counters = if events.contains("instructions:u") {
        "yes"
    } else {
        "no-counters"
    };
    let arch = uname_m();
    let vcpus = nproc_s();
    let hyper = lscpu_field("Hypervisor vendor")
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    fs::write(
        meta,
        format!(
            "CPU={cpu}\nARCH={arch}\nEVENTS={events}\nCOUNTERS={counters}\nVCPUS={vcpus}\nHYPERVISOR={hyper}\n"
        ),
    )
    .with_context(|| format!("{}: cannot write", meta.display()))?;
    Ok(format!(
        "{arch}, {cpu}, {vcpus} vCPUs, {} GB RAM; perf events: {} ({counters})",
        free_gb(),
        if events.is_empty() { "none" } else { &events }
    ))
}

/// The KEY=value lines ab-probe wrote.
pub fn read_meta(meta: &Path) -> Result<HashMap<String, String>> {
    let text =
        fs::read_to_string(meta).with_context(|| format!("{}: cannot read", meta.display()))?;
    Ok(text
        .lines()
        .filter_map(|l| l.split_once('='))
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect())
}

// ---------------------------------------------------------------------------
// ab-run

const AB_HEADER: &str = "job\tarch\tcpu\tcounters\tslice\tthreads\trep\tpos\tside\tstatus\twall_s\tuser_s\tsys_s\tcpu_s\trss_kib\tinstr_u\tinstr_all\tcounted_pct\tout_sha\torder";

pub fn ab_run(a: &AbRunArgs) -> Result<()> {
    let sides: [char; 4] = match a.order.as_str() {
        "ABBA" => ['A', 'B', 'B', 'A'],
        "BAAB" => ['B', 'A', 'A', 'B'],
        o => return Err(exit_with(1, format!("ORDER must be ABBA or BAAB, not {o}"))),
    };
    let meta = read_meta(&a.meta)?;
    let m = |k: &str| meta.get(k).cloned().unwrap_or_default();
    let tmp = TempDir::new("ab-run.")?;
    if !nonempty(&a.out) {
        fs::write(&a.out, format!("{AB_HEADER}\n"))
            .with_context(|| format!("{}: cannot write", a.out.display()))?;
    }
    let ctx = AbCtx {
        job: a.job.clone(),
        arch: m("ARCH"),
        cpu: m("CPU"),
        counters: m("COUNTERS"),
        events: m("EVENTS"),
        order: a.order.clone(),
        out: a.out.clone(),
        tmp,
    };
    for slice in a.slices.split_whitespace() {
        let input = a.exports.join(format!("{slice}.ndjson"));
        if !input.is_file() {
            return Err(exit_with(1, format!("no export {}", input.display())));
        }
        for t in a.threads.split_whitespace() {
            for rep in 1..=a.reps {
                for (i, side) in sides.iter().enumerate() {
                    let (bin, flags) = if *side == 'A' {
                        (&a.a_bin, &a.a_flags)
                    } else {
                        (&a.b_bin, &a.b_flags)
                    };
                    ctx.one(*side, bin, flags, &input, slice, t, rep, i + 1)?;
                }
            }
        }
    }
    Ok(())
}

struct AbCtx {
    job: String,
    arch: String,
    cpu: String,
    counters: String,
    events: String,
    order: String,
    out: PathBuf,
    tmp: TempDir,
}

impl AbCtx {
    #[allow(clippy::too_many_arguments)]
    fn one(
        &self,
        side: char,
        bin: &Path,
        flags: &str,
        input: &Path,
        slice: &str,
        t: &str,
        rep: u32,
        pos: usize,
    ) -> Result<()> {
        let (time, perf, so, se) = (
            self.tmp.path("time"),
            self.tmp.path("perf"),
            self.tmp.path("stdout"),
            self.tmp.path("stderr"),
        );
        let mut cmd = vec![
            bin.display().to_string(),
            "check".into(),
            "-j".into(),
            t.to_string(),
        ];
        cmd.extend(flags.split_whitespace().map(String::from));
        cmd.push(input.display().to_string());
        let timed = gnu_time(&time, &cmd);
        let _ = fs::remove_file(&time);
        let _ = fs::remove_file(&perf);
        warm(&[input]);
        let mut status = if !self.events.is_empty() {
            let mut p: Vec<String> = vec![
                "perf".into(),
                "stat".into(),
                "-x,".into(),
                "-e".into(),
                self.events.clone(),
                "-o".into(),
                perf.display().to_string(),
                "--".into(),
            ];
            p.extend(timed.iter().cloned());
            run_to(&p, &so, &se, None, &[])?
        } else {
            run_to(&timed, &so, &se, None, &[])?
        };
        // perf stat that cannot count exits before the command runs: time it
        // again without perf, with no counts.
        if time_line(&time).is_none() {
            let err = fs::read(&se).unwrap_or_default();
            let head = String::from_utf8_lossy(&err[..err.len().min(200)]).replace('\n', " ");
            eprintln!("perf stat did not run the command ({head}); timing it without perf");
            let _ = fs::remove_file(&perf);
            status = run_to(&timed, &so, &se, None, &[])?;
        }
        // GNU time reports a command killed by a signal on stderr: keep it
        // out of the output's hash, which is the command's own.
        let err = fs::read(&se).unwrap_or_default();
        let err = strip_time_notes(&err);
        fs::write(&se, &err)?;
        let [wall, user, sys, rss] = time_line(&time).unwrap_or_default();
        let (mut iu, mut ia, mut pct) = (String::new(), String::new(), String::new());
        if nonempty(&perf) {
            let rows = perf_csv(&perf);
            let pick = |ev: &str| {
                rows.iter()
                    .filter(|f| fld(f, 3) == ev && is_digits(fld(f, 1)))
                    .map(|f| fld(f, 1).to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            iu = pick("instructions:u");
            ia = pick("instructions");
            // The share of the run each counter was counting (below 100 if
            // perf had to multiplex them).
            pct = min_pct(&rows);
        }
        let mut h = Vec::new();
        h.extend_from_slice(format!("status {status}\n-- stdout\n").as_bytes());
        h.extend_from_slice(&fs::read(&so).unwrap_or_default());
        h.extend_from_slice(b"-- stderr\n");
        h.extend_from_slice(&err);
        let sha = sha256_hex(&h)[..16].to_string();
        let cpu_s = format!("{:.2}", num(&user) + num(&sys));
        let row = [
            self.job.as_str(),
            &self.arch,
            &self.cpu,
            &self.counters,
            slice,
            t,
            &rep.to_string(),
            &pos.to_string(),
            &side.to_string(),
            &status.to_string(),
            &wall,
            &user,
            &sys,
            &cpu_s,
            &rss,
            &iu,
            &ia,
            &pct,
            &sha,
            &self.order,
        ]
        .join("\t");
        append_line(&self.out, &row)?;
        let rss_mib = rss.parse::<u64>().unwrap_or(0) / 1024;
        let mut msg = format!(
            "{slice} -j{t} rep {rep} #{pos} {side}: status {status}, wall {wall}s, CPU {cpu_s}s, RSS {rss_mib} MiB, instructions:u {}, output {sha}",
            if iu.is_empty() { "-" } else { &iu }
        );
        if status != 0 {
            let e = String::from_utf8_lossy(&err);
            let last = e.lines().last().unwrap_or("");
            msg.push_str(&format!(" ({})", cut(last, 200)));
        }
        println!("{msg}");
        Ok(())
    }
}

/// Without GNU time's own lines ("Command exited with non-zero status",
/// "Command terminated by signal").
fn strip_time_notes(err: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(err.len());
    for l in err.split_inclusive(|&b| b == b'\n') {
        if l.starts_with(b"Command exited with non-zero status")
            || l.starts_with(b"Command terminated by signal")
        {
            continue;
        }
        out.extend_from_slice(l);
    }
    out
}

/// The smallest "counted %" (field 5) of the instructions lines, as given.
fn min_pct(rows: &[Vec<String>]) -> String {
    let mut best: Option<(f64, String)> = None;
    for f in rows {
        let p = fld(f, 5);
        if fld(f, 3).starts_with("instructions") && !p.is_empty() {
            let v = num(p);
            if best.as_ref().is_none_or(|(b, _)| v < *b) {
                best = Some((v, p.to_string()));
            }
        }
    }
    best.map(|b| b.1).unwrap_or_default()
}

/// A number as awk reads one (0 if it is none).
pub fn num(s: &str) -> f64 {
    let s = s.trim_start();
    let end = s
        .char_indices()
        .take_while(|&(i, c)| {
            c.is_ascii_digit()
                || c == '.'
                || ((c == '-' || c == '+') && i == 0)
                || c == 'e'
                || c == 'E'
        })
        .map(|(i, c)| i + c.len_utf8())
        .last()
        .unwrap_or(0);
    let mut t = &s[..end];
    while !t.is_empty() {
        if let Ok(v) = t.parse::<f64>() {
            return v;
        }
        t = &t[..t.len() - 1];
    }
    0.0
}

// ---------------------------------------------------------------------------
// probe

/// Returns the Markdown report and writes the counter picked to `choice`.
pub fn probe(choice: &Path) -> Result<String> {
    let pkgs = vec![
        "valgrind".to_string(),
        "time".into(),
        "linux-tools-common".into(),
        format!("linux-tools-{}", uname_r()),
    ];
    prepare_perf(
        &pkgs,
        &["linux-tools-generic"],
        Path::new("/tmp/probe-apt.log"),
    );
    let work = probe_work();
    // A perf event: its count, or what perf said instead.
    let count = |ev: &str| -> String {
        let mut args: Vec<String> = [
            "perf",
            "stat",
            "-x,",
            "-e",
            ev,
            "-o",
            "/tmp/probe-perf",
            "--",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        args.extend(work.iter().cloned());
        let err = Path::new("/tmp/probe-perf-err");
        let st = match fs::File::create(err) {
            Ok(f) => status_within(
                command(&args)
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(f),
                PERF_LIMIT,
            )
            .is_some_and(|s| s.success()),
            Err(_) => false,
        };
        if !st {
            let e = fs::read(err).unwrap_or_default();
            return String::from_utf8_lossy(&e[..e.len().min(300)]).replace('\n', " ");
        }
        let v: Vec<String> = perf_csv(Path::new("/tmp/probe-perf"))
            .iter()
            .filter(|f| fld(f, 3) == ev)
            .map(|f| fld(f, 1).to_string())
            .collect();
        v.join("\n")
    };
    let mut md = String::new();
    md.push_str("### Instruction counters on this runner\n\n");
    md.push_str(&format!(
        "- CPU: {}, {} vCPUs, {} GB RAM\n",
        lscpu_field("Model name"),
        nproc_s(),
        free_gb()
    ));
    md.push_str(&format!(
        "- kernel: {}; hypervisor: {}\n",
        uname_r(),
        lscpu_field("Hypervisor vendor")
    ));
    let dmesg = stdout_within(Command::new("sudo").arg("dmesg"), SHORT_LIMIT);
    let pmu = Regex::new(r"(?i)Performance Events|PMU").unwrap();
    let stamp = Regex::new(r"^\[[^\]]*\] ").unwrap();
    let pmu_lines: String = dmesg
        .lines()
        .filter(|l| pmu.is_match(l))
        .take(3)
        .map(|l| format!("{};", stamp.replace(l, "")))
        .collect();
    md.push_str(&format!("- PMU in dmesg: `{pmu_lines}`\n"));
    let pv = output_within(
        Command::new("perf").arg("--version").stdin(Stdio::null()),
        SHORT_LIMIT,
    )
    .map(|o| {
        let mut b = o.stdout;
        b.extend_from_slice(&o.stderr);
        String::from_utf8_lossy(&b)
            .lines()
            .next()
            .unwrap_or("")
            .to_string()
    })
    .unwrap_or_default();
    md.push_str(&format!("- perf: {pv}\n\n"));
    md.push_str("| method | result |\n|---|---|\n");
    let mut picked = "none";
    for ev in ["instructions", "instructions:u", "cycles", "task-clock"] {
        let r = count(ev);
        md.push_str(&format!(
            "| `perf stat -e {ev}` | {} |\n",
            if r.is_empty() { "(empty)" } else { &r }
        ));
        if is_digits(&r) && picked == "none" {
            match ev {
                "instructions" => picked = "perf",
                "instructions:u" => picked = "perf-u",
                _ => {}
            }
        }
    }
    let mut args: Vec<String> = [
        "valgrind",
        "--tool=cachegrind",
        "--cache-sim=no",
        "--cachegrind-out-file=/tmp/probe-cg",
        "--",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    args.extend(work);
    let mut cg = String::new();
    let run = output_within(command(&args).stdin(Stdio::null()), CACHEGRIND_LIMIT);
    if run.is_none() {
        cg.push_str("valgrind: not found or out of time");
    }
    if let Some(o) = run {
        cg.push_str(&String::from_utf8_lossy(&o.stdout));
        cg.push_str(&String::from_utf8_lossy(&o.stderr));
        if o.status.success() {
            for l in fs::read_to_string("/tmp/probe-cg")
                .unwrap_or_default()
                .lines()
            {
                if let Some(r) = l.strip_prefix("summary:") {
                    if !cg.is_empty() && !cg.ends_with('\n') {
                        cg.push('\n');
                    }
                    cg.push_str(r.split_whitespace().next().unwrap_or(""));
                    cg.push('\n');
                }
            }
        }
    }
    let cg = chomp(&cg).lines().last().unwrap_or("").to_string();
    md.push_str(&format!(
        "| `valgrind --tool=cachegrind` (Ir) | {} |\n",
        if cg.is_empty() { "failed" } else { &cg }
    ));
    if picked == "none" && is_digits(&cg) {
        picked = "cachegrind";
    }
    md.push_str(&format!("\nCounter used: **{picked}**\n"));
    fs::write(choice, format!("{picked}\n"))
        .with_context(|| format!("{}: cannot write", choice.display()))?;
    Ok(md)
}

// ---------------------------------------------------------------------------
// measure

pub struct Measure<'a> {
    pub name: &'a str,
    pub out: &'a Path,
    pub cmd: &'a str,
    pub counter: &'a str,
    pub round: &'a str,
    pub notes: Option<&'a Path>,
    /// The directory the command runs in (default: ours).
    pub dir: Option<&'a Path>,
    /// TMPDIR for the command, if set.
    pub tmpdir: Option<&'a Path>,
}

const MEASURE_HEADER: &str = "run\tround\tstatus\tverdict\twall_s\tuser_s\tsys_s\tcpu_s\trss_mib\tginstructions\tcounter\tlast_line";

pub fn measure(m: &Measure) -> Result<()> {
    let tmp = TempDir::new("measure.")?;
    let (time, perf, log) = (tmp.path("time"), tmp.path("perf"), tmp.path("log"));
    let mut counter = m.counter.to_string();
    let sh = vec!["sh".to_string(), "-c".into(), m.cmd.to_string()];
    let timed = gnu_time(&time, &sh);
    let tmpdir = m.tmpdir.map(|p| p.display().to_string());
    let env: Vec<(&str, &str)> = tmpdir
        .as_deref()
        .map(|t| ("TMPDIR", t))
        .into_iter()
        .collect();
    let ev = if counter == "perf-u" {
        "instructions:u"
    } else {
        "instructions"
    };
    let mut status = match counter.as_str() {
        "perf" | "perf-u" => {
            let mut p: Vec<String> = ["perf", "stat", "-x,", "-e", ev, "-o"]
                .iter()
                .map(|s| s.to_string())
                .collect();
            p.push(perf.display().to_string());
            p.push("--".into());
            p.extend(timed.iter().cloned());
            run_to(&p, &log, &log, m.dir, &env)?
        }
        _ => run_to(&timed, &log, &log, m.dir, &env)?,
    };
    // perf stat that cannot open the counter ("instructions not supported",
    // as on some VMs without hardware counters) exits before the command
    // runs: GNU time wrote nothing. Run it again without perf, with no
    // count, rather than record the run as failed.
    if counter.starts_with("perf") && time_line(&time).is_none() {
        let text = String::from_utf8_lossy(&fs::read(&log).unwrap_or_default()).into_owned();
        let joined: String = text
            .lines()
            .filter(|l| !blank(l))
            .take(3)
            .map(|l| format!("{l} "))
            .collect();
        let why = cut(&joined, 200).to_string();
        eprintln!(
            "{}: perf stat gave no count, run again without it: {why}",
            m.name
        );
        if let Some(n) = m.notes {
            append_line(
                n,
                &format!(
                    "- {}, round {}: `perf stat -e {ev}` did not run ({}); timed again without it, with no count.",
                    m.name,
                    m.round,
                    if why.is_empty() { "no output" } else { &why }
                ),
            )?;
        }
        counter = "none".into();
        status = run_to(&timed, &log, &log, m.dir, &env)?;
    }
    let [wall, user, sys, rss_kib] = time_line(&time).unwrap_or_default();

    let mut ginstr = String::new();
    match counter.as_str() {
        "perf" | "perf-u" => {
            let rows = perf_csv(&perf);
            let n = rows
                .iter()
                .find(|f| fld(f, 3).starts_with("instructions") && is_digits(fld(f, 1)))
                .map(|f| fld(f, 1).to_string());
            if let Some(n) = n {
                ginstr = format!("{:.1}", num(&n) / 1e9);
            } else if let Some(notes) = m.notes {
                let text = fs::read_to_string(&perf).unwrap_or_default();
                let l = text
                    .lines()
                    .find(|l| l.contains("instructions"))
                    .unwrap_or("");
                append_line(
                    notes,
                    &format!(
                        "- {}, round {}: perf stat gave no count (`{}`).",
                        m.name,
                        m.round,
                        cut(l, 120)
                    ),
                )?;
            }
        }
        "cachegrind" => {
            let cglog = tmp.path("cglog");
            let mut args: Vec<String> = [
                "valgrind",
                "--tool=cachegrind",
                "--cache-sim=no",
                "--trace-children=yes",
            ]
            .iter()
            .map(|s| s.to_string())
            .collect();
            args.push(format!(
                "--cachegrind-out-file={}",
                tmp.path("cg.%p").display()
            ));
            args.push("--".into());
            args.extend(sh.iter().cloned());
            let cgstatus = run_to(&args, &cglog, &cglog, m.dir, &env)?;
            // One file per process; each has a "summary: Ir" line. No count
            // unless the run under valgrind ended as the plain one did
            // (gruszka, for one, reserves more address space than valgrind
            // gives a program).
            if cgstatus == status {
                let mut s = 0.0;
                for e in fs::read_dir(&tmp.0)?.flatten() {
                    if e.file_name().to_string_lossy().starts_with("cg.") {
                        for l in fs::read_to_string(e.path()).unwrap_or_default().lines() {
                            if l.starts_with("summary:") {
                                s += num(l.split_whitespace().nth(1).unwrap_or(""));
                            }
                        }
                    }
                }
                if s != 0.0 {
                    ginstr = format!("{:.1}", s / 1e9);
                }
            } else {
                let text =
                    String::from_utf8_lossy(&fs::read(&cglog).unwrap_or_default()).into_owned();
                let last = text.lines().rfind(|l| !l.starts_with("==")).unwrap_or("");
                eprintln!(
                    "{}: status {status}, under cachegrind {cgstatus}: {last}",
                    m.name
                );
            }
        }
        _ => {}
    }

    let verdict = match status {
        0 => "accepted",
        1 => "rejected",
        2 => "declined",
        _ => "error",
    };
    let text = String::from_utf8_lossy(&fs::read(&log).unwrap_or_default()).into_owned();
    let last = text
        .lines()
        .rfind(|l| !blank(l))
        .unwrap_or("")
        .replace('\t', " ");
    let last = cut(&last, 200);
    if !nonempty(m.out) {
        fs::write(m.out, format!("{MEASURE_HEADER}\n"))
            .with_context(|| format!("{}: cannot write", m.out.display()))?;
    }
    let cpu = format!("{:.2}", num(&user) + num(&sys));
    let rss_mib = rss_kib.parse::<u64>().unwrap_or(0) / 1024;
    let g = if ginstr.is_empty() { "-" } else { &ginstr };
    append_line(
        m.out,
        &[
            m.name,
            m.round,
            &status.to_string(),
            verdict,
            &wall,
            &user,
            &sys,
            &cpu,
            &rss_mib.to_string(),
            g,
            &counter,
            last,
        ]
        .join("\t"),
    )?;
    println!(
        "{} (round {}): {verdict}, wall {wall}s, CPU {cpu}s, RSS {rss_mib} MiB, {g} G instructions",
        m.name, m.round
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// report

/// The pairs whose ratios are given, nitrolean first.
const PAIRS: [(&str, &str); 7] = [
    ("nitrolean -j1", "nano-lean -j1"),
    ("nitrolean -j4", "nano-lean -j4"),
    ("nitrolean -j1", "gruszka (susz pack + 1 worker)"),
    ("nitrolean -j4", "gruszka (susz pack + 4 workers)"),
    ("nitrolean -j4", "gruszka alone (4 workers)"),
    ("nitrolean -j1", "lean4lean"),
    ("nitrolean -j1", "leanchecker"),
];

/// The Markdown summary of measure's rows, and a line for each run that did
/// not accept.
pub fn report(tsv: &str) -> (String, Vec<String>) {
    let rows: Vec<Vec<&str>> = tsv
        .lines()
        .skip(1)
        .map(|l| l.split('\t').collect())
        .collect();
    let f = |r: &Vec<&str>, i: usize| -> String { r.get(i - 1).copied().unwrap_or("").to_string() };
    let mut runs: Vec<String> = Vec::new();
    for r in &rows {
        let n = f(r, 1);
        if !runs.contains(&n) {
            runs.push(n);
        }
    }
    let mut rounds: Vec<String> = rows.iter().map(|r| f(r, 2)).collect();
    rounds.sort();
    rounds.dedup();
    // The median of column c of run r ("-" if it has no numbers).
    let median = |run: &str, c: usize| -> String {
        let mut v: Vec<String> = rows
            .iter()
            .filter(|r| f(r, 1) == run && f(r, c) != "-")
            .map(|r| f(r, c))
            .collect();
        v.sort_by(|a, b| {
            num(a)
                .partial_cmp(&num(b))
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let n = v.len();
        if n == 0 {
            "-".into()
        } else if n % 2 == 1 {
            v[n / 2].clone()
        } else {
            format!("{:.2}", (num(&v[n / 2 - 1]) + num(&v[n / 2])) / 2.0)
        }
    };
    let ratio = |a: &str, b: &str| -> String {
        if a == "-" || b == "-" || num(b) == 0.0 {
            "-".into()
        } else {
            format!("{:.2}", num(a) / num(b))
        }
    };
    let mut md = String::new();
    md.push_str(&format!(
        "Medians over {} rounds; in each round the runs alternate between the checkers.\n\n",
        rounds.len()
    ));
    md.push_str(
        "| run | verdicts | G instructions | wall s | user s | sys s | CPU s | peak RSS MiB |\n",
    );
    md.push_str("|---|---|--:|--:|--:|--:|--:|--:|\n");
    let mut med: HashMap<(String, usize), String> = HashMap::new();
    for r in &runs {
        for c in 5..=10 {
            med.insert((r.clone(), c), median(r, c));
        }
        let mut verdicts: Vec<(String, usize)> = Vec::new();
        for row in rows.iter().filter(|row| &f(row, 1) == r) {
            let v = f(row, 4);
            match verdicts.iter_mut().find(|(k, _)| *k == v) {
                Some(e) => e.1 += 1,
                None => verdicts.push((v, 1)),
            }
        }
        let v: Vec<String> = verdicts.iter().map(|(k, n)| format!("{k} ×{n}")).collect();
        let g = |c: usize| med[&(r.clone(), c)].clone();
        md.push_str(&format!(
            "| {r} | {} | {} | {} | {} | {} | {} | {} |\n",
            v.join(", "),
            g(10),
            g(5),
            g(6),
            g(7),
            g(8),
            g(9)
        ));
    }
    md.push_str("\nRatios of the medians, nitrolean / the other checker (below 1: nitrolean used less):\n\n");
    md.push_str("| nitrolean | other | instructions | wall | CPU | peak RSS |\n");
    md.push_str("|---|---|--:|--:|--:|--:|\n");
    for (a, b) in PAIRS {
        let (Some(_), Some(_)) = (med.get(&(a.to_string(), 5)), med.get(&(b.to_string(), 5)))
        else {
            continue;
        };
        let g = |r: &str, c: usize| med[&(r.to_string(), c)].clone();
        md.push_str(&format!(
            "| {a} | {b} | {} | {} | {} | {} |\n",
            ratio(&g(a, 10), &g(b, 10)),
            ratio(&g(a, 5), &g(b, 5)),
            ratio(&g(a, 8), &g(b, 8)),
            ratio(&g(a, 9), &g(b, 9))
        ));
    }
    md.push_str("\n<details><summary>All runs</summary>\n\n");
    md.push_str("| run | round | verdict | G instructions | wall s | user s | sys s | CPU s | peak RSS MiB |\n");
    md.push_str("|---|--:|---|--:|--:|--:|--:|--:|--:|\n");
    let mut bad = Vec::new();
    for r in &rows {
        md.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            f(r, 1),
            f(r, 2),
            f(r, 4),
            f(r, 10),
            f(r, 5),
            f(r, 6),
            f(r, 7),
            f(r, 8),
            f(r, 9)
        ));
        if f(r, 4) != "accepted" {
            bad.push(format!(
                "not accepted: {}, round {} ({})",
                f(r, 1),
                f(r, 2),
                f(r, 12)
            ));
        }
    }
    md.push_str("\n</details>\n");
    (md, bad)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn report_medians_and_ratios() {
        let tsv = format!(
            "{MEASURE_HEADER}\n\
             nitrolean -j1\t1\t0\taccepted\t10.00\t9.00\t1.00\t10.00\t100\t50.0\tperf\tok\n\
             nano-lean -j1\t1\t0\taccepted\t20.00\t18.00\t2.00\t20.00\t200\t-\tperf\tok\n\
             nitrolean -j1\t2\t0\taccepted\t12.00\t9.00\t1.00\t10.00\t101\t51.0\tperf\tok\n\
             nano-lean -j1\t2\t1\trejected\t21.00\t18.00\t2.00\t20.00\t200\t-\tperf\tbad\n"
        );
        let (md, bad) = report(&tsv);
        assert!(md.starts_with("Medians over 2 rounds;"), "{md}");
        assert!(
            md.contains(
                "| nitrolean -j1 | accepted ×2 | 50.50 | 11.00 | 9.00 | 1.00 | 10.00 | 100.50 |"
            ),
            "{md}"
        );
        assert!(
            md.contains("| nano-lean -j1 | accepted ×1, rejected ×1 | - | 20.50 |"),
            "{md}"
        );
        assert!(
            md.contains("| nitrolean -j1 | nano-lean -j1 | - | 0.54 | 0.50 | 0.50 |"),
            "{md}"
        );
        assert_eq!(
            bad,
            vec!["not accepted: nano-lean -j1, round 2 (bad)".to_string()]
        );
    }

    #[test]
    fn report_odd_median_keeps_the_text() {
        let tsv = format!(
            "{MEASURE_HEADER}\nx\t1\t0\taccepted\t3.10\t1\t1\t2\t5\t-\tnone\t\nx\t2\t0\taccepted\t10.0\t1\t1\t2\t5\t-\tnone\t\nx\t3\t0\taccepted\t9\t1\t1\t2\t5\t-\tnone\t\n"
        );
        let (md, _) = report(&tsv);
        assert!(
            md.contains("| x | accepted ×3 | - | 9 | 1 | 1 | 2 | 5 |"),
            "{md}"
        );
    }

    #[test]
    fn time_notes_are_stripped() {
        let e =
            b"warn\nCommand exited with non-zero status 1\nlast\nCommand terminated by signal 9\n";
        assert_eq!(strip_time_notes(e), b"warn\nlast\n");
    }

    #[test]
    fn min_pct_and_num() {
        let rows = vec![
            "123,,instructions:u,100,100.00,,"
                .split(',')
                .map(String::from)
                .collect::<Vec<_>>(),
            "456,,instructions,100,87.50,,"
                .split(',')
                .map(String::from)
                .collect(),
            "9,,cycles,100,10.00,,"
                .split(',')
                .map(String::from)
                .collect(),
        ];
        assert_eq!(min_pct(&rows), "87.50");
        assert_eq!(num("12.5abc"), 12.5);
        assert_eq!(num(""), 0.0);
        assert_eq!(cut("héllo", 2), "h");
    }

    #[test]
    fn bounded_commands() {
        let t0 = Instant::now();
        let mut slow = Command::new("sleep");
        slow.arg("30").stdin(Stdio::null());
        assert!(status_within(&mut slow, Duration::from_millis(200)).is_none());
        assert!(t0.elapsed() < Duration::from_secs(10));
        let mut quick = Command::new("echo");
        quick.arg("hi").stdin(Stdio::null());
        let o = output_within(&mut quick, Duration::from_secs(30)).expect("ran");
        assert!(o.status.success());
        assert_eq!(o.stdout, b"hi\n");
        let mut missing = Command::new("/nonexistent/command");
        assert!(status_within(&mut missing, Duration::from_secs(1)).is_none());
    }
}
