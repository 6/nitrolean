//! `cargo xtask bench profile OUT.md RAW_DIR`: where the cycles go, for
//! nitrolean and gruszka alike: hardware counters per run, then per-symbol
//! profiles on cycles and instructions.
//!
//! Given the export (IN), the work directory (W, holding in.susz and
//! gruszka/) and the nitrolean binary (NL). Needs perf with hardware
//! counters.
//!
//! 1. perf stat, once per command (nitrolean -j1 and -j4; gruszka with its
//!    packer at 1 and 4 workers; gruszka alone at 1 worker), with every
//!    event of `CANDIDATES` this machine's perf can count (each one tried
//!    first on a small command). Counters beyond the PMU's are multiplexed
//!    and scaled; perf prints the share of time each was counted. Beside
//!    each run, the most memory in transparent huge pages (AnonHugePages,
//!    summed over the checker's processes), sampled every 2 seconds.
//! 2. perf record -e cycles:u -e instructions:u, one sample every 1000003
//!    events, for nitrolean -j1 and gruszka alone at 1 worker; by symbol,
//!    with each symbol's cycles, instructions and their ratio (IPC), and by
//!    shared object.
//! 3. perf record on loads that missed L2, branch misses and completed page
//!    walks (those this machine counts), one sample every 20011, for
//!    nitrolean -j1 and -j4 and gruszka alone at 1 worker, by symbol.
//! 4. The same loads and mispredicted branches by source line, as precisely
//!    as perf samples them here (`perf_lines`), for nitrolean -j1 and
//!    gruszka alone at 1 worker.
//!
//! OUT.md gets the tables; RAW_DIR the perf stat output and the reports.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use anyhow::{Context, Result};

use crate::perf_lines;
use crate::util::absolute;

const PERIOD: u64 = 1000003;
const MPERIOD: u64 = 20011;

/// Generic events, then Intel ones (perf's names for this CPU's events,
/// where it knows them), then the top-down group, then Arm PMUv3 ones. Kept if they count on
/// `true`.
const CANDIDATES: &[&str] = &[
    "cycles:u",
    "instructions:u",
    "cycles:k",
    "instructions:k",
    "branches:u",
    "branch-misses:u",
    "L1-dcache-loads:u",
    "L1-dcache-load-misses:u",
    "LLC-loads:u",
    "LLC-load-misses:u",
    "cache-references:u",
    "cache-misses:u",
    "dTLB-loads:u",
    "dTLB-load-misses:u",
    "iTLB-load-misses:u",
    "l2_rqsts.references:u",
    "l2_rqsts.miss:u",
    "mem_load_retired.l1_miss:u",
    "mem_load_retired.l2_miss:u",
    "mem_load_retired.l3_miss:u",
    "dtlb_load_misses.walk_completed:u",
    "dtlb_load_misses.walk_active:u",
    "dtlb_load_misses.stlb_hit:u",
    "cycle_activity.stalls_total:u",
    "cycle_activity.stalls_l1d_miss:u",
    "cycle_activity.stalls_l2_miss:u",
    "cycle_activity.stalls_l3_miss:u",
    "exe_activity.bound_on_loads:u",
    "machine_clears.count:u",
    "int_misc.recovery_cycles:u",
    "{slots,topdown-retiring,topdown-bad-spec,topdown-fe-bound,topdown-be-bound}",
    // Arm PMUv3 (perf's names on Neoverse cores): refills by level, page
    // walks, mispredicts and frontend/backend stall cycles.
    "l1d_cache_refill:u",
    "l1i_cache_refill:u",
    "l2d_cache:u",
    "l2d_cache_refill:u",
    "l2d_cache_lmiss_rd:u",
    "l3d_cache_refill:u",
    "ll_cache_miss_rd:u",
    "mem_access:u",
    "l1d_tlb_refill:u",
    "l2d_tlb_refill:u",
    "dtlb_walk:u",
    "itlb_walk:u",
    "br_mis_pred_retired:u",
    "stall_frontend:u",
    "stall_backend:u",
    "stall_backend_mem:u",
    "stall_slot_frontend:u",
    "stall_slot_backend:u",
    "page-faults",
    "task-clock",
    "context-switches",
    "cpu-migrations",
];

struct Ctx {
    raw: PathBuf,
    input: PathBuf,
    w: PathBuf,
}

impl Ctx {
    /// Reads the export and the packed file once, into the page cache.
    fn warm(&self) {
        for f in [self.input.clone(), self.w.join("in.susz")] {
            if let Ok(mut r) = fs::File::open(&f) {
                let _ = std::io::copy(&mut r, &mut std::io::sink());
            }
        }
    }

    fn note(&self, line: &str) -> Result<()> {
        let mut f = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.raw.join("record-notes.txt"))?;
        writeln!(f, "{line}")?;
        Ok(())
    }
}

/// The exit status as the shell's `$?` gives it.
fn shell_status(st: std::process::ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    st.code().unwrap_or_else(|| 128 + st.signal().unwrap_or(0))
}

/// The AnonHugePages (KiB) of every process whose name is `name`, summed.
fn thp_now(name: &str) -> u64 {
    let Ok(rd) = fs::read_dir("/proc") else {
        return 0;
    };
    let mut sum = 0;
    for e in rd.flatten() {
        let p = e.path();
        let is_pid = e
            .file_name()
            .to_str()
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()));
        if !is_pid {
            continue;
        }
        let Ok(comm) = fs::read_to_string(p.join("comm")) else {
            continue;
        };
        if comm.trim_end_matches('\n') != name {
            continue;
        }
        let Ok(s) = fs::read_to_string(p.join("smaps_rollup")) else {
            continue;
        };
        for l in s.lines() {
            if let Some(rest) = l.strip_prefix("AnonHugePages:") {
                sum += rest
                    .split_whitespace()
                    .next()
                    .and_then(|v| v.parse::<u64>().ok())
                    .unwrap_or(0);
            }
        }
    }
    sum
}

/// The events of `CANDIDATES` this machine's perf counts.
fn probe_events() -> Vec<String> {
    let probe = Path::new("/tmp/profile-probe");
    let mut evs = Vec::new();
    for e in CANDIDATES {
        let ok = Command::new("perf")
            .args(["stat", "-x,", "-e", e, "-o"])
            .arg(probe)
            .args(["--", "true"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success());
        if !ok {
            continue;
        }
        let text = fs::read_to_string(probe).unwrap_or_default();
        if !text.contains("<not supported>") && !text.contains("<not counted>") {
            evs.push(e.to_string());
        }
    }
    evs
}

/// One run under perf stat, from `dir`, with the most memory in huge pages
/// of the processes named `proc`; a line in stat-index.tsv.
fn count_run(c: &Ctx, events: &str, name: &str, proc: &str, dir: &Path, cmd: &str) -> Result<()> {
    let f = c.raw.join(format!("stat-{}.csv", perf_lines::tag(name)));
    c.warm();
    let mut child = Command::new("perf")
        .current_dir(dir)
        .env("TMPDIR", &c.w)
        .args(["stat", "-x,", "-e", events, "-o"])
        .arg(&f)
        .args(["--", "sh", "-c", cmd])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .context("cannot run perf")?;
    let mut max = 0;
    let status = loop {
        if let Some(st) = child.try_wait()? {
            break shell_status(st);
        }
        max = max.max(thp_now(proc));
        std::thread::sleep(Duration::from_secs(2));
    };
    let mut idx = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(c.raw.join("stat-index.tsv"))?;
    writeln!(idx, "{name}\t{status}\t{max}\t{}", f.display())?;
    Ok(())
}

/// Per-symbol samples of `evlist` (comma-separated), one every `per`
/// events: report-TAG.txt and report-dso-TAG.txt.
fn record(c: &Ctx, name: &str, dir: &Path, evlist: &str, per: u64, cmd: &str) -> Result<()> {
    let tag = perf_lines::tag(name);
    let d = c.w.join(format!("perf-{tag}.data"));
    let mut rec = Command::new("perf");
    rec.current_dir(dir).args(["record", "-q"]);
    for e in evlist.split(',').filter(|e| !e.is_empty()) {
        rec.args(["-e", e]);
    }
    rec.arg("-c")
        .arg(per.to_string())
        .arg("-o")
        .arg(&d)
        .args(["--", "sh", "-c", cmd])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    c.warm();
    if !rec.status().is_ok_and(|s| s.success()) {
        return c.note(&format!("{name}: perf record failed"));
    }
    for (sort, file) in [
        ("symbol", format!("report-{tag}.txt")),
        ("dso", format!("report-dso-{tag}.txt")),
    ] {
        let out = fs::File::create(c.raw.join(file))?;
        let _ = Command::new("perf")
            .arg("report")
            .arg("-i")
            .arg(&d)
            .args(["--stdio", "--no-children", "-n", "--sort", sort])
            .stdin(Stdio::null())
            .stdout(out)
            .stderr(Stdio::null())
            .status();
    }
    let _ = fs::remove_file(&d);
    Ok(())
}

/// A shell-quoted word, as the script's `'...'` around paths.
fn q(p: &Path) -> String {
    format!("'{}'", p.display())
}

pub fn profile(out: &Path, raw: &Path, input: &Path, w: &Path, nl: &Path) -> Result<()> {
    let raw = absolute(raw);
    fs::create_dir_all(&raw).with_context(|| format!("{}: cannot create", raw.display()))?;
    let c = Ctx {
        raw: raw.clone(),
        input: input.to_path_buf(),
        w: w.to_path_buf(),
    };
    let gdir = w.join("gruszka");
    let gbin = gdir.join("target/release/gruszka");
    let susz = w.join("in.susz");
    let evs = probe_events();
    let events = evs.join(",");

    let nl1 = format!("{} check -j 1 {}", q(nl), q(input));
    let nl4 = format!("{} check -j 4 {}", q(nl), q(input));
    let g_alone1 = format!("{} {} 1", q(&gbin), q(&susz));

    fs::write(raw.join("stat-index.tsv"), "")?;
    count_run(&c, &events, "nitrolean -j1", "nitrolean", w, &nl1)?;
    count_run(
        &c,
        &events,
        "gruszka (susz pack + 1 worker)",
        "gruszka",
        &gdir,
        &format!("scripts/arena-run {} 1", q(input)),
    )?;
    count_run(
        &c,
        &events,
        "gruszka alone (1 worker)",
        "gruszka",
        &gdir,
        &g_alone1,
    )?;
    count_run(&c, &events, "nitrolean -j4", "nitrolean", w, &nl4)?;
    count_run(
        &c,
        &events,
        "gruszka (susz pack + 4 workers)",
        "gruszka",
        &gdir,
        &format!("scripts/arena-run {} 4", q(input)),
    )?;

    let cyc = "cycles:u,instructions:u";
    record(&c, "nitrolean -j1", w, cyc, PERIOD, &nl1)?;
    record(
        &c,
        "gruszka alone (1 worker)",
        &gdir,
        cyc,
        PERIOD,
        &g_alone1,
    )?;

    // Where the misses are: loads that missed L2, branch misses and
    // completed page walks, by symbol, where this machine counts them.
    let mevents = [
        "mem_load_retired.l2_miss:u",
        "branch-misses:u",
        "dtlb_load_misses.walk_completed:u",
        "l2d_cache_refill:u",
        "br_mis_pred_retired:u",
        "dtlb_walk:u",
    ]
    .iter()
    .filter(|e| evs.iter().any(|x| x == *e))
    .copied()
    .collect::<Vec<_>>()
    .join(",");
    if !mevents.is_empty() {
        record(&c, "misses nitrolean -j1", w, &mevents, MPERIOD, &nl1)?;
        record(&c, "misses nitrolean -j4", w, &mevents, MPERIOD, &nl4)?;
        record(
            &c,
            "misses gruszka alone (1 worker)",
            &gdir,
            &mevents,
            MPERIOD,
            &g_alone1,
        )?;
    }

    // By source line. nitrolean is built with line tables when profiling
    // (CARGO_PROFILE_RELEASE_DEBUG), gruszka's release profile has them.
    let s = |p: &Path| p.display().to_string();
    let runs = [
        (
            "lines nitrolean -j1",
            nl.to_path_buf(),
            w.to_path_buf(),
            vec![s(nl), "check".into(), "-j".into(), "1".into(), s(input)],
        ),
        (
            "lines gruszka alone (1 worker)",
            gbin.clone(),
            gdir.clone(),
            vec![s(&gbin), s(&susz), "1".into()],
        ),
    ];
    for (name, bin, dir, cmd) in runs {
        c.warm();
        if let Err(e) = perf_lines::lines(&raw, name, MPERIOD, &bin, &dir, &cmd) {
            eprintln!("perf-lines: {e:#}");
            c.note(&format!("{name}: cargo xtask perf-lines failed"))?;
        }
    }

    let md = report(&raw, &events, &mevents)?;
    fs::write(out, md).with_context(|| format!("{}: cannot write", out.display()))?;
    Ok(())
}

/// A file's text without its trailing newlines, as `$(cat FILE)`; empty if
/// it can't be read.
fn cat_trimmed(p: &str) -> String {
    fs::read_to_string(p)
        .unwrap_or_default()
        .trim_end_matches('\n')
        .to_string()
}

/// The fields of the lines of perf stat's CSV whose count is a number.
fn stat_rows(csv: &str) -> Vec<Vec<&str>> {
    csv.lines()
        .map(|l| l.split(',').collect::<Vec<_>>())
        .filter(|f| {
            let v = f[0];
            !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit() || b == b'.')
        })
        .collect()
}

/// One perf stat run's table and its derived ratios.
fn stat_table(csv: &str) -> String {
    let mut s = String::new();
    let rows = stat_rows(csv);
    let get = |r: &Vec<&str>, i: usize| r.get(i).copied().unwrap_or("").to_string();
    for r in &rows {
        let _ = writeln!(s, "| {} | {} | {} |", get(r, 2), get(r, 0), get(r, 4));
    }
    let mut v: HashMap<String, f64> = HashMap::new();
    for r in &rows {
        v.insert(get(r, 2), r[0].parse().unwrap_or(0.0));
    }
    let g = |k: &str| v.get(k).copied().unwrap_or(0.0);
    let has = |k: &str| v.contains_key(k);
    let cyc = g("cycles:u");
    if cyc > 0.0 {
        let ins = g("instructions:u");
        let _ = write!(s, "\nIPC (user) {:.3}", ins / cyc);
        if ins > 0.0 {
            if has("branch-misses:u") {
                let _ = write!(
                    s,
                    "; branch misses per 1000 instructions {:.2}",
                    1000.0 * g("branch-misses:u") / ins
                );
            }
            if has("LLC-load-misses:u") {
                let _ = write!(
                    s,
                    "; LLC load misses per 1000 {:.3}",
                    1000.0 * g("LLC-load-misses:u") / ins
                );
            }
            if has("l2_rqsts.miss:u") {
                let _ = write!(
                    s,
                    "; L2 misses per 1000 {:.2}",
                    1000.0 * g("l2_rqsts.miss:u") / ins
                );
            }
            if has("dTLB-load-misses:u") {
                let _ = write!(
                    s,
                    "; dTLB load misses per 1000 {:.3}",
                    1000.0 * g("dTLB-load-misses:u") / ins
                );
            }
        }
        for (k, what) in [
            ("dtlb_load_misses.walk_active:u", "page-walk cycles"),
            ("cycle_activity.stalls_l3_miss:u", "L3-miss stall cycles"),
            ("cycle_activity.stalls_total:u", "all stall cycles"),
        ] {
            if has(k) {
                let _ = write!(s, "; {what} {:.1}%", 100.0 * g(k) / cyc);
            }
        }
        if g("cycles:k") > 0.0 {
            let _ = write!(
                s,
                "; kernel cycles {:.1}% of user",
                100.0 * g("cycles:k") / cyc
            );
        }
        s.push('\n');
    }
    s
}

/// A sum of samples as awk prints it ("" if there is none).
fn awk_num(x: Option<f64>) -> String {
    match x {
        None => String::new(),
        Some(v) if v.fract() == 0.0 && v.abs() < 1e15 => format!("{}", v as i64),
        Some(v) => format!("{v}"),
    }
}

/// The symbols of a perf report, by the samples of each of its events
/// (one section per event, "# Samples: N of event 'E'", then lines "pct
/// samples [.] symbol"): table rows for the top `top` by the first event,
/// in billions of events (the sample period `per`), with the ratio of the
/// second to the first if `ratio`.
fn by_symbol(report: &str, top: usize, per: u64, ratio: bool) -> String {
    let mut order: Vec<String> = Vec::new();
    let mut ev = String::new();
    let mut n: HashMap<(String, String), f64> = HashMap::new();
    let mut syms: Vec<String> = Vec::new();
    let mut seen_sym = std::collections::HashSet::new();
    for line in report.lines() {
        if line.starts_with("# Samples: ")
            && let Some(i) = line.rfind(" of event ")
        {
            ev = line[i + " of event ".len()..].replace('\'', "");
            if !order.contains(&ev) {
                order.push(ev.clone());
            }
            continue;
        }
        let f: Vec<&str> = line.split_whitespace().collect();
        if line.starts_with('#') || f.len() < 3 {
            continue;
        }
        let k = if f[2].len() == 3 && f[2].starts_with('[') && f[2].ends_with(']') {
            3
        } else {
            2
        };
        let s = strip_dash_groups(&f[k.min(f.len())..].join(" "));
        let v: f64 = awk_lead_num(f[1]);
        *n.entry((ev.clone(), s.clone())).or_insert(0.0) += v;
        if ev == order.first().map(String::as_str).unwrap_or("") && seen_sym.insert(s.clone()) {
            syms.push(s);
        }
    }
    // Each symbol's line: its counts, tab-separated, then the symbol.
    let mut lines: Vec<(f64, String, Vec<Option<f64>>, String)> = syms
        .into_iter()
        .map(|s| {
            let counts: Vec<Option<f64>> = order
                .iter()
                .map(|e| n.get(&(e.clone(), s.clone())).copied())
                .collect();
            let mut line = String::new();
            for c in &counts {
                line.push_str(&awk_num(*c));
                line.push('\t');
            }
            line.push_str(&s);
            (
                counts.first().copied().flatten().unwrap_or(0.0),
                line,
                counts,
                s,
            )
        })
        .collect();
    // sort -t$'\t' -k1,1nr: by the first count, most first; ties by the
    // whole line.
    lines.sort_by(|a, b| {
        b.0.partial_cmp(&a.0)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.1.as_bytes().cmp(b.1.as_bytes()))
    });
    let mut out = String::new();
    for (_, _, counts, s) in lines.into_iter().take(top) {
        let _ = write!(out, "| {s}");
        let c: Vec<f64> = counts.iter().map(|c| c.unwrap_or(0.0)).collect();
        for x in &c {
            let _ = write!(out, " | {:.3}", x * per as f64 / 1e9);
        }
        if ratio {
            let r = if c.first().copied().unwrap_or(0.0) > 0.0 {
                format!("{:.2}", c.get(1).copied().unwrap_or(0.0) / c[0])
            } else {
                "-".into()
            };
            let _ = write!(out, " | {r}");
        }
        out.push_str(" |\n");
    }
    out
}

/// `s` without its trailing `( +-)+` (awk's `sub(/( +-)+$/, "", s)`).
fn strip_dash_groups(s: &str) -> String {
    let b = s.as_bytes();
    let mut end = b.len();
    loop {
        if end == 0 || b[end - 1] != b'-' {
            break;
        }
        let mut i = end - 1;
        let mut spaces = 0;
        while i > 0 && b[i - 1] == b' ' {
            i -= 1;
            spaces += 1;
        }
        if spaces == 0 {
            break;
        }
        end = i;
    }
    s[..end].to_string()
}

/// awk's value of a field: its leading number, else 0.
fn awk_lead_num(s: &str) -> f64 {
    let mut end = 0;
    for (i, ch) in s.char_indices() {
        let ok = ch.is_ascii_digit()
            || (ch == '.' && !s[..i].contains('.'))
            || (i == 0 && (ch == '-' || ch == '+'));
        if !ok {
            break;
        }
        end = i + ch.len_utf8();
    }
    s[..end].parse().unwrap_or(0.0)
}

/// The first 8 lines of each event's section of a by-shared-object report.
fn dso_head(report: &str) -> String {
    let mut out = String::new();
    let mut n = 0;
    for l in report.lines() {
        if l.starts_with("# Samples") {
            out.push_str(l);
            out.push('\n');
            n = 0;
            continue;
        }
        if !l.starts_with('#') && l.split_whitespace().count() >= 3 {
            if n < 8 {
                out.push_str(l);
                out.push('\n');
            }
            n += 1;
        }
    }
    out
}

fn nonempty(p: &Path) -> bool {
    fs::metadata(p).is_ok_and(|m| m.len() > 0)
}

/// OUT.md, from the files in `raw`.
fn report(raw: &Path, events: &str, mevents: &str) -> Result<String> {
    let mut o = String::new();
    o.push_str("### Hardware counters\n\n");
    let _ = writeln!(
        o,
        "One run each under `perf stat`. Events this machine's perf counts: `{events}`."
    );
    let _ = writeln!(
        o,
        "THP: `{}`, defrag `{}`.",
        cat_trimmed("/sys/kernel/mm/transparent_hugepage/enabled"),
        cat_trimmed("/sys/kernel/mm/transparent_hugepage/defrag")
    );
    o.push('\n');
    let index = fs::read_to_string(raw.join("stat-index.tsv")).unwrap_or_default();
    for l in index.lines() {
        let mut it = l.splitn(4, '\t');
        let name = it.next().unwrap_or("");
        let status = it.next().unwrap_or("");
        let thp: u64 = it.next().unwrap_or("0").parse().unwrap_or(0);
        let f = it.next().unwrap_or("");
        let _ = writeln!(
            o,
            "#### {name} (exit {status}, at most {} MiB in huge pages)\n",
            thp / 1024
        );
        o.push_str("| event | count | counted % |\n|---|--:|--:|\n");
        match fs::read_to_string(f) {
            Ok(csv) => o.push_str(&stat_table(&csv)),
            Err(e) => eprintln!("{f}: {e}"),
        }
        o.push('\n');
    }
    for name in ["nitrolean -j1", "gruszka alone (1 worker)"] {
        let tag = perf_lines::tag(name);
        let f = raw.join(format!("report-{tag}.txt"));
        if !nonempty(&f) {
            continue;
        }
        let _ = writeln!(o, "### {name} by symbol (top 60 by user cycles)\n");
        o.push_str("| symbol | G cycles | G instructions | IPC |\n|---|--:|--:|--:|\n");
        o.push_str(&by_symbol(&fs::read_to_string(&f)?, 60, PERIOD, true));
        o.push('\n');
        o.push_str("By shared object (samples of each event):\n\n```\n");
        let dso = fs::read_to_string(raw.join(format!("report-dso-{tag}.txt"))).unwrap_or_default();
        o.push_str(&dso_head(&dso));
        o.push_str("```\n\n");
    }
    for name in [
        "misses nitrolean -j1",
        "misses nitrolean -j4",
        "misses gruszka alone (1 worker)",
    ] {
        let tag = perf_lines::tag(name);
        let f = raw.join(format!("report-{tag}.txt"));
        if !nonempty(&f) {
            continue;
        }
        let _ = writeln!(
            o,
            "### {name} by symbol (top 40 by the first event; billions of: {mevents})\n"
        );
        let _ = writeln!(o, "| symbol | {} |", mevents.replace(',', " | "));
        let cols = vec!["--:"; mevents.split(',').count()].join("|");
        let _ = writeln!(o, "|---|{cols}|");
        o.push_str(&by_symbol(&fs::read_to_string(&f)?, 40, MPERIOD, false));
        o.push('\n');
    }
    let mut lines: Vec<PathBuf> = fs::read_dir(raw)?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("lines-") && n.ends_with(".md"))
                && p.is_file()
        })
        .collect();
    lines.sort();
    for p in lines {
        o.push_str(&fs::read_to_string(p)?);
    }
    if let Ok(notes) = fs::read_to_string(raw.join("record-notes.txt")) {
        o.push_str(&notes);
    }
    Ok(o)
}

#[cfg(test)]
mod tests {
    use super::*;

    const REPORT: &str = "\
# To display the perf.data header info, please use --header/--header-only options.
#
# Samples: 30  of event 'cycles:u'
# Event count (approx.): 30000090
#
# Overhead       Samples  Symbol
# ........  ............  ......
#
    50.00%            15  [.] nitrolean::whnf
    30.00%             9  [.] memcpy  -  -
    20.00%             6  [.] alpha beta

# Samples: 20  of event 'instructions:u'
#
    60.00%            12  [.] nitrolean::whnf
    40.00%             8  [.] memcpy  -  -
";

    #[test]
    fn symbols_by_first_event() {
        let t = by_symbol(REPORT, 60, 1000003, true);
        assert_eq!(
            t,
            "| nitrolean::whnf | 0.015 | 0.012 | 0.80\n\
             | memcpy | 0.009 | 0.008 | 0.89 |\n\
             | alpha beta | 0.006 | 0.000 | 0.00 |\n"
                .replace("0.80\n", "0.80 |\n")
        );
        let t = by_symbol(REPORT, 1, 20011, false);
        assert_eq!(t, "| nitrolean::whnf | 0.000 | 0.000 |\n");
    }

    #[test]
    fn ties_by_whole_line() {
        let r = "# Samples: 2 of event 'e'\n 50% 1 [.] b\n 50% 1 [.] a\n";
        assert_eq!(
            by_symbol(r, 9, 1000000000, false),
            "| a | 1.000 |\n| b | 1.000 |\n"
        );
    }

    #[test]
    fn dash_groups() {
        assert_eq!(strip_dash_groups("memcpy - -"), "memcpy");
        assert_eq!(strip_dash_groups("a-b"), "a-b");
        assert_eq!(strip_dash_groups("x -"), "x");
    }

    #[test]
    fn stat_lines_and_ratios() {
        let csv = "# started on Sun\n\n\
                   2000,,cycles:u,100,100.00,,\n\
                   3000,,instructions:u,100,100.00,,\n\
                   30,,branch-misses:u,100,50.00,,\n\
                   100,,cycles:k,100,100.00,,\n\
                   <not counted>,,LLC-loads:u,0,0.00,,\n\
                   12.50,msec,task-clock,100,100.00,,\n";
        assert_eq!(
            stat_table(csv),
            "| cycles:u | 2000 | 100.00 |\n\
             | instructions:u | 3000 | 100.00 |\n\
             | branch-misses:u | 30 | 50.00 |\n\
             | cycles:k | 100 | 100.00 |\n\
             | task-clock | 12.50 | 100.00 |\n\
             \nIPC (user) 1.500; branch misses per 1000 instructions 10.00; kernel cycles 5.0% of user\n"
        );
        assert_eq!(
            stat_table("5,,task-clock,1,100.00,,\n"),
            "| task-clock | 5 | 100.00 |\n"
        );
    }

    #[test]
    fn dso_sections() {
        let mut r = String::from("# Samples: 3 of event 'x'\n");
        for i in 0..10 {
            r.push_str(&format!(" 1% {i} lib{i}.so\n"));
        }
        let h = dso_head(&r);
        assert_eq!(h.lines().count(), 9);
        assert!(h.contains("lib7.so") && !h.contains("lib8.so"));
    }
}
