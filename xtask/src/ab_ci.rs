//! `cargo xtask ab-ci ...`: the steps of the A/B benchmark workflow
//! (.github/workflows/ab-bench.yml and its actions ab-build and ab-measure),
//! each reading its inputs from the environment the step sets.
//!
//!   setup        resolve both refs, check the inputs, pick the cache keys
//!   export-need  which exports the cache lacks
//!   exports      build those exports
//!   build        build one commit (profile-guided; BOLT if asked)
//!   probe        prepare a measuring machine and describe it
//!   slices       take the slices from the exports
//!   quadruples   run the quadruples (`cargo xtask bench ab-run`)
//!   aggregate    the summary, from every machine's rows

use std::fs;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail};

use crate::bench::AbRunArgs;
use crate::ci::{df, env, gh_append, gh_error};
use crate::util::{git, log, run, sha256_file, squash};

#[derive(clap::Subcommand)]
pub enum Cmd {
    /// Resolve the refs, check the inputs and write the job's outputs.
    Setup,
    /// Which exports the cache lacks (FULL, REP, FULL_HIT, REP_HIT).
    ExportNeed,
    /// Build the exports the cache lacks (FULL, REP: true or false).
    Exports,
    /// Build one commit as the Mathlib benchmark builds nitrolean.
    Build {
        /// Its checkout.
        #[arg(long)]
        dir: PathBuf,
        /// rustc's -C target-cpu (empty or default for the default).
        #[arg(long, env = "CPU", default_value = "")]
        cpu: String,
        /// Also lay out the code with BOLT (true or false).
        #[arg(long, env = "BOLT", default_value = "false")]
        bolt: String,
    },
    /// Prepare this machine for the quadruples and describe it.
    Probe,
    /// Take the slices (SLICES) from the exports.
    Slices,
    /// Run the quadruples (JOB, SLICES, THREADS, REPS, B_FLAGS).
    Quadruples,
    /// Write the summary and the artifact from every machine's rows.
    Aggregate,
}

pub fn main(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::Setup => setup(),
        Cmd::ExportNeed => export_need(),
        Cmd::Exports => exports(),
        Cmd::Build { dir, cpu, bolt } => build(&dir, &cpu, bolt == "true"),
        Cmd::Probe => probe(),
        Cmd::Slices => slices(),
        Cmd::Quadruples => quadruples(),
        Cmd::Aggregate => aggregate(),
    }
}

fn home() -> PathBuf {
    PathBuf::from(env("HOME"))
}

fn runner_temp() -> PathBuf {
    PathBuf::from(env("RUNNER_TEMP"))
}

fn git_ok(args: &[&str]) -> Option<String> {
    let o = git(Path::new("."))
        .args(args)
        .stderr(Stdio::null())
        .output()
        .ok()?;
    o.status
        .success()
        .then(|| String::from_utf8_lossy(&o.stdout).trim_end().to_string())
}

/// A ref as a commit, trying origin's branch first.
fn resolve(r: &str) -> Result<String> {
    git_ok(&[
        "rev-parse",
        "--verify",
        "-q",
        &format!("origin/{r}^{{commit}}"),
    ])
    .or_else(|| git_ok(&["rev-parse", "--verify", "-q", &format!("{r}^{{commit}}")]))
    .ok_or_else(|| gh_error(&format!("cannot resolve {r}")))
}

fn in_range(s: &str, lo: u64, hi: u64) -> bool {
    !s.is_empty()
        && s.bytes().all(|b| b.is_ascii_digit())
        && s.parse::<u64>().is_ok_and(|n| (lo..=hi).contains(&n))
}

fn setup() -> Result<()> {
    let base = resolve(&env("BASE"))?;
    let cand = resolve(&env("CANDIDATE"))?;
    let jobs = env("JOBS");
    if !in_range(&jobs, 1, 128) {
        return Err(gh_error("jobs must be 1 to 128"));
    }
    let reps = env("REPS");
    if !in_range(&reps, 1, 20) {
        return Err(gh_error("reps must be 1 to 20"));
    }
    let threads = squash(&env("THREADS"));
    let re = regex::Regex::new(r"^[0-9]+( [0-9]+)*$").unwrap();
    if !re.is_match(&threads) {
        return Err(gh_error("threads: numbers, space-separated"));
    }
    let slices = squash(&env("SLICES"));
    let (mut full_key, mut rep25s_key) = (String::new(), String::new());
    for s in slices.split(' ').filter(|s| !s.is_empty()) {
        match s {
            "full" | "head10" | "head25" | "head50" => full_key = env("FULL_KEY"),
            "rep25s" => rep25s_key = env("REP25S_KEY"),
            _ => return Err(gh_error(&format!("unknown slice {s}"))),
        }
    }
    if slices.is_empty() {
        return Err(gh_error("no slice"));
    }
    let (x86, arm) = (env("X86_CPU"), env("ARM_CPU"));
    let mut cx86 = squash(&env("CAND_X86_CPU"));
    let mut carm = squash(&env("CAND_ARM_CPU"));
    if cx86.is_empty() {
        cx86 = x86.clone();
    }
    if carm.is_empty() {
        carm = arm.clone();
    }
    let cpu_re = regex::Regex::new(r"^[a-z0-9][a-z0-9._-]*$").unwrap();
    for c in [&cx86, &carm] {
        if !cpu_re.is_match(c) {
            return Err(gh_error(&format!("bad target-cpu {c}")));
        }
    }
    let same = base == cand && env("BOLT") != "true" && cx86 == x86 && carm == arm;
    let n: u64 = jobs.parse()?;
    let list: Vec<String> = (1..=n).map(|i| i.to_string()).collect();
    let out = format!(
        "same={same}\ncandidate_x86_cpu={cx86}\ncandidate_arm_cpu={carm}\nbase_sha={base}\ncandidate_sha={cand}\njobs=[{}]\nslices={slices}\nthreads={threads}\nreps={reps}\nfull_key={full_key}\nrep25s_key={rep25s_key}\n",
        list.join(",")
    );
    print!("{out}");
    gh_append("GITHUB_OUTPUT", &out)
}

fn export_need() -> Result<()> {
    let full = !env("FULL").is_empty() && env("FULL_HIT") != "true";
    let rep25s = !env("REP").is_empty() && env("REP_HIT") != "true";
    gh_append("GITHUB_OUTPUT", &format!("full={full}\nrep25s={rep25s}\n"))?;
    println!("build the full export: {full}; build rep25s: {rep25s}");
    Ok(())
}

/// Runs `f`, then prints how long it took (as `time` did).
fn timed<T>(what: &str, f: impl FnOnce() -> Result<T>) -> Result<T> {
    let t = std::time::Instant::now();
    let r = f();
    log(what, &format!("{:.1} s", t.elapsed().as_secs_f64()));
    r
}

fn exports() -> Result<()> {
    let h = home();
    if env("FULL") == "true" {
        fs::create_dir_all(h.join("ab-export"))?;
        timed("mathlib fetch", || {
            crate::mathlib::fetch(crate::mathlib::FetchArgs {
                out: h.join("ab-export/full.ndjson"),
                work: Some(h.join("mathlib4")),
            })
        })?;
    }
    if env("REP") == "true" {
        timed("rep25s-build", || {
            crate::mathlib::rep25s_build(
                &h.join("mathlib4"),
                &h.join("ab-export-rep25s/rep25s.ndjson"),
            )
        })?;
    }
    let _ = fs::remove_dir_all(h.join("mathlib4"));
    let _ = fs::remove_dir_all(h.join(".cache/mathlib"));
    df(&["/"], true);
    Ok(())
}

/// The Rust version a mise.toml names.
pub fn mise_rust(text: &str) -> Option<String> {
    let a = regex::Regex::new(r#"^rust = \{ *version = "([^"]*)".*"#).unwrap();
    let b = regex::Regex::new(r#"^rust = "([^"]*)".*"#).unwrap();
    text.lines().find_map(|l| {
        a.captures(l)
            .or_else(|| b.captures(l))
            .map(|c| c[1].to_string())
    })
}

/// The Rust toolchain that commit's mise.toml names (with llvm-tools for
/// the profile), then `cargo xtask pgo --repo` in its checkout, with that
/// toolchain; the binary goes to $RUNNER_TEMP/bin.
fn build(dir: &Path, cpu: &str, bolt: bool) -> Result<()> {
    let mise = fs::read_to_string(dir.join("mise.toml")).context("the commit's mise.toml")?;
    let v = mise_rust(&mise).context("no Rust version in the commit's mise.toml")?;
    crate::util::need("ab-ci", &["rustup"], "")?;
    run(Command::new("rustup").args([
        "toolchain",
        "install",
        &v,
        "--profile",
        "minimal",
        "-c",
        "llvm-tools",
    ]))?;
    let cpu = if cpu == "default" { "" } else { cpu };
    let mut c = Command::new("cargo");
    c.args(["xtask", "pgo", "--repo"]);
    if bolt {
        c.args(["--bolt", "--bolt-dir", "/usr/lib/llvm-21/bin"]);
    }
    let flags = if cpu.is_empty() {
        String::new()
    } else {
        format!("-C target-cpu={cpu}")
    };
    c.arg(format!("--rustflags={flags}"))
        .env("RUSTUP_TOOLCHAIN", &v)
        .current_dir(dir);
    run(&mut c)?;
    let bin_dir = runner_temp().join("bin");
    fs::create_dir_all(&bin_dir)?;
    let bin = bin_dir.join("nitrolean");
    fs::copy(dir.join("target/release/nitrolean"), &bin).context("copying the binary")?;
    run(Command::new(&bin).arg("--version"))?;
    println!("{}  {}", sha256_file(&bin)?, bin.display());
    Ok(())
}

fn probe() -> Result<()> {
    let t = runner_temp();
    let meta = t.join("meta.env");
    gh_append("GITHUB_ENV", &format!("META={}", meta.display()))?;
    let line = crate::bench::ab_probe_write(&meta)?;
    println!("{line}");
    fs::write(t.join("machine.txt"), format!("{line}\n"))?;
    df(&["/", "/mnt"], false);
    Ok(())
}

/// The first `n` lines of `from` into `to`, as `head -n N`.
pub fn head_lines(from: &Path, to: &Path, n: u64) -> Result<()> {
    let mut r = BufReader::with_capacity(
        1 << 20,
        fs::File::open(from).with_context(|| format!("{}", from.display()))?,
    );
    let mut w = BufWriter::with_capacity(
        1 << 20,
        fs::File::create(to).with_context(|| format!("{}", to.display()))?,
    );
    let mut left = n;
    while left > 0 {
        let buf = r.fill_buf()?;
        if buf.is_empty() {
            break;
        }
        let mut take = buf.len();
        for (i, &b) in buf.iter().enumerate() {
            if b == b'\n' {
                left -= 1;
                if left == 0 {
                    take = i + 1;
                    break;
                }
            }
        }
        w.write_all(&buf[..take])?;
        r.consume(take);
    }
    w.flush()?;
    Ok(())
}

/// headNN: the first NN% of the full export's lines (a prefix of an export
/// is a valid export).
fn slices() -> Result<()> {
    let h = home();
    let e = h.join("ab-slices");
    fs::create_dir_all(&e)?;
    gh_append("GITHUB_ENV", &format!("EXPORTS={}", e.display()))?;
    let full = h.join("ab-export/full.ndjson");
    let list = env("SLICES");
    let slices: Vec<&str> = list.split_whitespace().collect();
    for s in &slices {
        let dest = e.join(format!("{s}.ndjson"));
        let link = |target: &Path| -> Result<()> {
            let _ = fs::remove_file(&dest);
            std::os::unix::fs::symlink(target, &dest).with_context(|| format!("{}", dest.display()))
        };
        match *s {
            "full" => link(&full)?,
            "rep25s" => link(&h.join("ab-export-rep25s/rep25s.ndjson"))?,
            "head10" => head_lines(&full, &dest, 11208172)?,
            "head25" => head_lines(&full, &dest, 28020430)?,
            "head50" => head_lines(&full, &dest, 56040859)?,
            _ => {
                println!("unknown slice {s}");
                return Err(crate::util::exit_with(1, ""));
            }
        }
        let size = fs::metadata(&dest)
            .with_context(|| format!("{}", dest.display()))?
            .len();
        println!("{s}: {size} bytes");
    }
    // The full export is only kept if measured.
    if !slices.contains(&"full") {
        let _ = fs::remove_file(&full);
    }
    df(&["/"], true);
    Ok(())
}

/// Odd jobs run A/B/B/A, even jobs B/A/A/B, so that about half the machines
/// of each architecture, slice and thread count use each order.
fn quadruples() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let t = runner_temp();
    let arch = env("RUNNER_ARCH");
    let job = env("JOB");
    let a_bin = t.join(format!("bins/nitrolean-{arch}-A/nitrolean"));
    let b_bin = t.join(format!("bins/nitrolean-{arch}-B/nitrolean"));
    for b in [&a_bin, &b_bin] {
        fs::set_permissions(b, fs::Permissions::from_mode(0o755))
            .with_context(|| format!("{}", b.display()))?;
    }
    let n: u64 = job.parse().context("JOB")?;
    let order = if n % 2 == 1 { "ABBA" } else { "BAAB" };
    println!("order: {order}");
    for b in [&a_bin, &b_bin] {
        println!("{}  {}", sha256_file(b)?, b.display());
    }
    let reps = env("REPS");
    crate::bench::ab_run(&AbRunArgs {
        out: t.join(format!("rows-{arch}-{job}.tsv")),
        a_bin,
        b_bin,
        a_flags: env("A_FLAGS"),
        b_flags: env("B_FLAGS"),
        slices: env("SLICES"),
        exports: PathBuf::from(env("EXPORTS")),
        threads: env("THREADS"),
        reps: reps.parse().with_context(|| format!("REPS: {reps}"))?,
        order: order.into(),
        meta: PathBuf::from(env("META")),
        job: job.clone(),
    })?;
    let machine = fs::read_to_string(t.join("machine.txt")).unwrap_or_default();
    gh_append(
        "GITHUB_STEP_SUMMARY",
        &format!("### Job {job}\n\n{machine}"),
    )
}

/// Seconds since the epoch of an RFC 3339 time in UTC (2026-01-02T03:04:05Z).
pub fn epoch_secs(t: &str) -> Result<i64> {
    let b = t.as_bytes();
    let n = |r: std::ops::Range<usize>| -> Result<i64> {
        t.get(r)
            .and_then(|s| s.parse().ok())
            .with_context(|| format!("bad time {t}"))
    };
    if b.len() < 19 {
        bail!("bad time {t}");
    }
    let (y, m, d) = (n(0..4)?, n(5..7)?, n(8..10)?);
    let (hh, mm, ss) = (n(11..13)?, n(14..16)?, n(17..19)?);
    // Days from the civil date (Howard Hinnant's algorithm).
    let y2 = if m <= 2 { y - 1 } else { y };
    let era = y2.div_euclid(400);
    let yoe = y2 - era * 400;
    let mp = (m + 9) % 12;
    let doy = (153 * mp + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146097 + doe - 719468;
    Ok(days * 86400 + hh * 3600 + mm * 60 + ss)
}

/// The most jobs running at once, from (time, +1 or -1) events.
pub fn peak(lines: &str) -> i64 {
    let mut v: Vec<&str> = lines.lines().filter(|l| !l.is_empty()).collect();
    v.sort();
    let (mut n, mut m) = (0i64, 0i64);
    for l in v {
        n += l
            .rsplit('\t')
            .next()
            .and_then(|x| x.parse::<i64>().ok())
            .unwrap_or(0);
        m = m.max(n);
    }
    m
}

fn json_str(s: &str) -> String {
    serde_json::to_string(s).unwrap_or_default()
}

fn sorted_glob(dir: &Path, f: impl Fn(&Path) -> Option<PathBuf>) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(dir)
        .map(|rd| rd.flatten().filter_map(|e| f(&e.path())).collect())
        .unwrap_or_default();
    v.sort();
    v
}

fn aggregate() -> Result<()> {
    fs::create_dir_all("out")?;
    let rows = sorted_glob(Path::new("rows"), |p| {
        (p.extension().is_some_and(|e| e == "tsv") && p.is_file()).then(|| p.to_path_buf())
    });
    if rows.is_empty() {
        return Err(gh_error("no rows"));
    }
    let repo = env("GITHUB_REPOSITORY");
    let gh_run = env("GITHUB_RUN_ID");
    let created = crate::util::output(Command::new("gh").args([
        "api",
        &format!("repos/{repo}/actions/runs/{gh_run}"),
        "--jq",
        ".created_at",
    ]))?;
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)?
        .as_secs() as i64;
    let secs = now - epoch_secs(created.trim())?;
    // How many measuring jobs ran at once, at most: +1 at each start, -1 at
    // each end, in time order.
    let events = crate::util::output(Command::new("gh").args([
        "api",
        "--paginate",
        &format!("repos/{repo}/actions/runs/{gh_run}/jobs?per_page=100"),
        "--jq",
        r#".jobs[] | select(.name | startswith("measure-x86 (") or startswith("measure-arm (")) |
                  select(.started_at != null) |
                  [.started_at, 1], [(.completed_at // "9999"), -1] | @tsv"#,
    ]))?;
    let peak = peak(&events);
    let bins = sorted_glob(Path::new("bins"), |p| {
        let f = p.join("nitrolean");
        f.is_file().then_some(f)
    });
    let mut bin_entries = Vec::new();
    for f in &bins {
        let key = f
            .parent()
            .and_then(|d| d.file_name())
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        bin_entries.push(format!(
            "    {}: {}",
            json_str(&key),
            json_str(&sha256_file(f)?)
        ));
    }
    let binaries = if bin_entries.is_empty() {
        "{}".to_string()
    } else {
        format!("{{\n{}\n  }}", bin_entries.join(",\n"))
    };
    let jobs = env("JOBS");
    let jr = match env("ARCH").as_str() {
        "x86" | "arm" => jobs.clone(),
        _ => format!("{jobs} per architecture"),
    };
    let cpu = |c: &str| {
        if c == "default" {
            "default".to_string()
        } else {
            format!("target-cpu {c}")
        }
    };
    let (x86, arm, cx86, carm) = (
        env("X86_CPU"),
        env("ARM_CPU"),
        env("CAND_X86_CPU"),
        env("CAND_ARM_CPU"),
    );
    let mut x86note = format!("x86_64 {}", cpu(&x86));
    let mut armnote = format!("aarch64 {}", cpu(&arm));
    if cx86 != x86 {
        x86note.push_str(&format!(" (B: {})", cpu(&cx86)));
    }
    if carm != arm {
        armnote.push_str(&format!(" (B: {})", cpu(&carm)));
    }
    let note = format!(
        "cargo xtask pgo --repo{}; {x86note}, {armnote}; measuring jobs: {}; at most {peak} measuring jobs ran at once",
        if env("BOLT") == "true" {
            ", candidate with --bolt"
        } else {
            ""
        },
        env("MEASURE")
    );
    let fields = [
        ("base_ref", env("BASE")),
        ("candidate_ref", env("CANDIDATE")),
        ("base_sha", env("BASE_SHA")),
        ("candidate_sha", env("CANDIDATE_SHA")),
        ("candidate_flags", env("FLAGS")),
        ("slices", env("SLICES")),
        ("threads", env("THREADS")),
        ("reps", env("REPS")),
        ("jobs_requested", jr),
        (
            "time_to_result",
            format!("{} min {} s", secs / 60, secs % 60),
        ),
        ("build_note", note),
    ];
    let mut json = String::from("{\n");
    for (k, v) in &fields {
        json.push_str(&format!("  {}: {},\n", json_str(k), json_str(v)));
    }
    json.push_str(&format!("  \"binaries\": {binaries}\n}}\n"));
    fs::write("out/build.json", json)?;
    let exe = std::env::current_exe()?;
    run(Command::new(exe)
        .args([
            "ab-summary",
            "out/build.json",
            "out/summary.md",
            "out/results.json",
        ])
        .args(&rows)
        .stdout(Stdio::null()))?;
    let mut all = String::new();
    for (i, r) in rows.iter().enumerate() {
        let text = fs::read_to_string(r)?;
        for (j, l) in text.lines().enumerate() {
            if j > 0 || i == 0 {
                all.push_str(l);
                all.push('\n');
            }
        }
    }
    fs::write("out/rows.tsv", all)?;
    let summary = fs::read_to_string("out/summary.md")?;
    gh_append("GITHUB_STEP_SUMMARY", &summary)?;
    let re = regex::Regex::new(r"^\*\*(PASS|FAIL|Overall)").unwrap();
    let hits: Vec<&str> = summary.lines().filter(|l| re.is_match(l)).collect();
    for l in &hits {
        println!("{l}");
    }
    if hits.is_empty() {
        return Err(crate::util::exit_with(
            1,
            "no PASS, FAIL or Overall line in the summary",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn times_and_peaks() {
        assert_eq!(epoch_secs("1970-01-01T00:00:00Z").unwrap(), 0);
        assert_eq!(epoch_secs("2026-11-29T14:45:30Z").unwrap(), 1795963530);
        let ev = "2026-01-01T00:00:02Z\t1\n2026-01-01T00:00:01Z\t1\n2026-01-01T00:00:03Z\t-1\n9999\t-1\n2026-01-01T00:00:04Z\t1\n";
        assert_eq!(peak(ev), 2);
    }

    #[test]
    fn mise_versions() {
        assert_eq!(
            mise_rust("[tools]\nrust = { version = \"1.100.0\", components = \"x\" }\n").as_deref(),
            Some("1.100.0")
        );
        assert_eq!(mise_rust("rust = \"1.90.0\"\n").as_deref(), Some("1.90.0"));
        assert_eq!(mise_rust("uv = \"1\"\n"), None);
    }

    #[test]
    fn head() {
        let d = std::env::temp_dir().join(format!("ab-ci-head-{}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        fs::write(d.join("a"), "1\n2\n3\n").unwrap();
        head_lines(&d.join("a"), &d.join("b"), 2).unwrap();
        assert_eq!(fs::read_to_string(d.join("b")).unwrap(), "1\n2\n");
        head_lines(&d.join("a"), &d.join("c"), 9).unwrap();
        assert_eq!(fs::read_to_string(d.join("c")).unwrap(), "1\n2\n3\n");
        let _ = fs::remove_dir_all(&d);
    }
}
