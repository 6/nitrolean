//! `cargo xtask ab-ci ...`: the steps of the A/B benchmark workflow
//! (.github/workflows/ab-bench.yml and its actions ab-build and ab-measure),
//! each reading its inputs from the environment the step sets.
//!
//!   setup        resolve both refs, check the inputs, pick the cache keys
//!   export-need  which exports the cache lacks
//!   exports      build those exports
//!   build        build one commit (profile-guided; BOLT if asked)
//!   fetch-bin    fetch a side's binary from a branch, check its SHA-256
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
    /// Fetch one side's binary from a branch of this repository (at its
    /// root, named as `bin_file` says, checked against its SHA256SUMS).
    FetchBin {
        /// The branch.
        #[arg(long)]
        branch: String,
        /// The commit setup found the branch at; fails if it has moved.
        #[arg(long, default_value = "")]
        commit: String,
        /// x86_64 or aarch64 (or the runner's X64 or ARM64).
        #[arg(long)]
        arch: String,
        /// The side the binary is for: A (baseline) or B (candidate).
        #[arg(long, default_value = "B")]
        side: String,
        /// Whether both sides take their binaries from this branch (true or
        /// false): then the files are nitrolean-<arch>-A and -B.
        #[arg(long, default_value = "false")]
        shared: String,
        /// Where to write the binary (made executable).
        #[arg(long)]
        out: PathBuf,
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
        Cmd::FetchBin {
            branch,
            commit,
            arch,
            side,
            shared,
            out,
        } => fetch_bin(&branch, &commit, &arch, &side, shared == "true", &out),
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
    let arch = env("ARCH");
    let (run_x86, run_arm) = (arch != "arm", arch != "x86");
    let arches: Vec<&str> = [(run_x86, "x86_64"), (run_arm, "aarch64")]
        .iter()
        .filter(|(r, _)| *r)
        .map(|(_, a)| *a)
        .collect();
    let base_bin = squash(&env("BASELINE_BIN"));
    let cand_bin = squash(&env("CANDIDATE_BIN"));
    let cand_ref = squash(&env("CANDIDATE"));
    let shared = !base_bin.is_empty() && base_bin == cand_bin;
    let empty = || BinSide {
        commit: String::new(),
        x86: String::new(),
        arm: String::new(),
    };
    // With baseline_bin, base is not used.
    let a_bin = if base_bin.is_empty() {
        empty()
    } else {
        bin_side(&base_bin, "A", shared, &arches)?
    };
    let base = if base_bin.is_empty() {
        resolve(&env("BASE"))?
    } else {
        a_bin.commit.clone()
    };
    let b_bin = if cand_bin.is_empty() {
        if cand_ref.is_empty() {
            return Err(gh_error("give candidate or candidate_bin"));
        }
        empty()
    } else {
        if !cand_ref.is_empty() {
            return Err(gh_error("give candidate or candidate_bin, not both"));
        }
        if env("BOLT") == "true"
            || !squash(&env("CAND_X86_CPU")).is_empty()
            || !squash(&env("CAND_ARM_CPU")).is_empty()
        {
            return Err(gh_error(
                "candidate_bolt, candidate_x86_cpu and candidate_arm_cpu build B: they do not apply with candidate_bin",
            ));
        }
        bin_side(&cand_bin, "B", shared, &arches)?
    };
    let cand = if cand_bin.is_empty() {
        resolve(&cand_ref)?
    } else {
        b_bin.commit.clone()
    };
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
    let same = base_bin.is_empty()
        && cand_bin.is_empty()
        && base == cand
        && env("BOLT") != "true"
        && cx86 == x86
        && carm == arm;
    // The sides the build jobs build: those not taken from a branch, and B
    // only if A's build cannot serve it.
    let mut built = Vec::new();
    if base_bin.is_empty() {
        built.push("\"A\"");
    }
    if cand_bin.is_empty() && !same {
        built.push("\"B\"");
    }
    let sides = format!("[{}]", built.join(","));
    let build = !built.is_empty();
    let n: u64 = jobs.parse()?;
    let list: Vec<String> = (1..=n).map(|i| i.to_string()).collect();
    let out = format!(
        "same={same}\nsides={sides}\nbuild={build}\nrun_x86={run_x86}\nrun_arm={run_arm}\nbin_shared={shared}\nbaseline_bin={base_bin}\nbaseline_bin_x86={}\nbaseline_bin_arm={}\ncandidate_bin={cand_bin}\ncandidate_bin_x86={}\ncandidate_bin_arm={}\ncandidate_x86_cpu={cx86}\ncandidate_arm_cpu={carm}\nbase_sha={base}\ncandidate_sha={cand}\njobs=[{}]\nslices={slices}\nthreads={threads}\nreps={reps}\nfull_key={full_key}\nrep25s_key={rep25s_key}\n",
        a_bin.x86,
        a_bin.arm,
        b_bin.x86,
        b_bin.arm,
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

/// The architectures a candidate binary branch may hold, as in its file
/// names (`nitrolean-x86_64`, `nitrolean-aarch64`), with the runner's names.
const BIN_ARCHES: [(&str, &str); 2] = [("x86_64", "X64"), ("aarch64", "ARM64")];

/// x86_64 or aarch64, from either name.
pub fn bin_arch(a: &str) -> Result<&'static str> {
    BIN_ARCHES
        .iter()
        .find(|(n, r)| a == *n || a == *r)
        .map(|(n, _)| *n)
        .with_context(|| format!("unknown architecture {a} (x86_64, aarch64, X64 or ARM64)"))
}

/// Whether `b` is a branch name git accepts (`git check-ref-format`).
pub fn bin_branch_ok(b: &str) -> bool {
    !b.is_empty()
        && !b.starts_with('-')
        && Command::new("git")
            .args(["check-ref-format", &format!("refs/heads/{b}")])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
}

/// The entries of a SHA256SUMS file (`sha256sum` output: the hash, a space,
/// a space or `*`, the name), as (name, lowercase hash). Fails on a
/// malformed line and on a name listed twice.
pub fn parse_sums(text: &str) -> Result<Vec<(String, String)>> {
    let mut v: Vec<(String, String)> = Vec::new();
    for (i, l) in text.lines().enumerate() {
        let l = l.trim_end_matches('\r');
        if l.trim().is_empty() {
            continue;
        }
        let bad = || anyhow::anyhow!("SHA256SUMS line {}: not `<sha256>  <name>`: {l}", i + 1);
        let (h, rest) = l.split_at_checked(64).ok_or_else(bad)?;
        if !h.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(bad());
        }
        let name = rest
            .strip_prefix("  ")
            .or_else(|| rest.strip_prefix(" *"))
            .ok_or_else(bad)?;
        let name = name.strip_prefix("./").unwrap_or(name);
        if name.is_empty() || name.contains('/') {
            return Err(bad());
        }
        if v.iter().any(|(n, _)| n == name) {
            bail!("SHA256SUMS lists {name} twice");
        }
        v.push((name.to_string(), h.to_ascii_lowercase()));
    }
    if v.is_empty() {
        bail!("SHA256SUMS lists no file");
    }
    Ok(v)
}

/// Checks `data`, the file `name`, against the SHA256SUMS entries; its
/// SHA-256 if it matches.
pub fn check_sum(sums: &[(String, String)], name: &str, data: &[u8]) -> Result<String> {
    let want = sums
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, h)| h)
        .with_context(|| format!("SHA256SUMS does not list {name}"))?;
    let got = crate::util::sha256_hex(data);
    if &got != want {
        bail!("{name}: SHA-256 {got}, SHA256SUMS says {want}");
    }
    Ok(got)
}

/// Checks `data` as `check_sum` does, then writes it to `out` and makes it
/// executable; nothing is written on a mismatch.
pub fn write_checked_bin(
    sums: &[(String, String)],
    name: &str,
    data: &[u8],
    out: &Path,
) -> Result<String> {
    use std::os::unix::fs::PermissionsExt;
    let h = check_sum(sums, name, data)?;
    if let Some(d) = out.parent().filter(|d| !d.as_os_str().is_empty()) {
        fs::create_dir_all(d).with_context(|| format!("{}", d.display()))?;
    }
    fs::write(out, data).with_context(|| format!("{}", out.display()))?;
    fs::set_permissions(out, fs::Permissions::from_mode(0o755))
        .with_context(|| format!("{}", out.display()))?;
    // Read back, so that what is measured is what was checked.
    let back = sha256_file(out)?;
    if back != h {
        let _ = fs::remove_file(out);
        bail!(
            "{}: SHA-256 {back} after writing, expected {h}",
            out.display()
        );
    }
    Ok(h)
}

/// The blob `spec` (`<commit>:<path>`) of the repository in the current
/// directory, or None if there is none.
fn git_blob(spec: &str) -> Result<Option<Vec<u8>>> {
    let o = git(Path::new("."))
        .args(["cat-file", "blob", spec])
        .stderr(Stdio::null())
        .output()
        .context("cannot run git")?;
    Ok(o.status.success().then_some(o.stdout))
}

/// The file holding side `side`'s (A or B) binary for `arch` on a binary
/// branch: `nitrolean-<arch>` when only that side takes its binary from the
/// branch, `nitrolean-<arch>-<side>` when both baseline_bin and
/// candidate_bin name it.
pub fn bin_file(arch: &str, side: &str, shared: bool) -> String {
    if shared {
        format!("nitrolean-{arch}-{side}")
    } else {
        format!("nitrolean-{arch}")
    }
}

/// The SHA256SUMS of a binary branch at `commit`.
fn branch_sums(branch: &str, commit: &str) -> Result<Vec<(String, String)>> {
    let sums = git_blob(&format!("{commit}:SHA256SUMS"))?
        .with_context(|| format!("{branch} has no SHA256SUMS at its root"))?;
    parse_sums(std::str::from_utf8(&sums).context("SHA256SUMS is not UTF-8")?)
        .with_context(|| branch.to_string())
}

/// Checks the files `names` of the binary branch at `commit` against its
/// SHA256SUMS; their SHA-256, in order. Fails if SHA256SUMS is missing or
/// malformed, or if a file is missing, not listed or has another hash.
/// Other files on the branch are not looked at.
fn branch_bins(branch: &str, commit: &str, names: &[String]) -> Result<Vec<String>> {
    let sums = branch_sums(branch, commit)?;
    let mut v = Vec::new();
    for name in names {
        let data = git_blob(&format!("{commit}:{name}"))?
            .with_context(|| format!("{branch} has no {name} at its root"))?;
        let h = check_sum(&sums, name, &data).with_context(|| branch.to_string())?;
        println!("{h}  {name} ({branch} at {commit})");
        v.push(h);
    }
    Ok(v)
}

/// Fetches `branch` (one commit deep) from origin, checks that it is still
/// at `commit` when given, and writes side `side`'s binary for `arch`
/// (`bin_file`) to `out` once its SHA-256 matches SHA256SUMS.
fn fetch_bin(
    branch: &str,
    commit: &str,
    arch: &str,
    side: &str,
    shared: bool,
    out: &Path,
) -> Result<()> {
    if !bin_branch_ok(branch) {
        return Err(gh_error(&format!("bad branch name {branch}")));
    }
    if side != "A" && side != "B" {
        return Err(gh_error(&format!("side {side}: A or B")));
    }
    let arch = bin_arch(arch)?;
    run(git(Path::new(".")).args([
        "fetch",
        "--no-tags",
        "--depth=1",
        "origin",
        &format!("refs/heads/{branch}"),
    ]))?;
    let head = crate::util::output(git(Path::new(".")).args([
        "rev-parse",
        "--verify",
        "FETCH_HEAD^{commit}",
    ]))?;
    let head = head.trim();
    if !commit.is_empty() && head != commit {
        return Err(gh_error(&format!(
            "{branch} is at {head}, not at {commit} as when the run started"
        )));
    }
    let name = bin_file(arch, side, shared);
    let sums = match branch_sums(branch, head) {
        Ok(s) => s,
        Err(e) => return Err(gh_error(&format!("{e:#}"))),
    };
    let data = git_blob(&format!("{head}:{name}"))?
        .ok_or_else(|| gh_error(&format!("{branch} has no {name} at its root")))?;
    let h = match write_checked_bin(&sums, &name, &data, out) {
        Ok(h) => h,
        Err(e) => return Err(gh_error(&format!("{branch}: {e:#}"))),
    };
    println!("{h}  {} ({name} from {branch} at {head})", out.display());
    Ok(())
}

/// A side's binary branch, checked by setup: its commit and the SHA-256 of
/// its binary for x86_64 and for aarch64 (empty where not run).
struct BinSide {
    commit: String,
    x86: String,
    arm: String,
}

/// Resolves the binary branch of side `side` and checks the files of the
/// architectures run (`arches`, of x86_64 and aarch64).
fn bin_side(branch: &str, side: &str, shared: bool, arches: &[&str]) -> Result<BinSide> {
    if !bin_branch_ok(branch) {
        return Err(gh_error(&format!("bad branch name {branch}")));
    }
    let commit = git_ok(&[
        "rev-parse",
        "--verify",
        "-q",
        &format!("refs/remotes/origin/{branch}^{{commit}}"),
    ])
    .ok_or_else(|| gh_error(&format!("no branch {branch}")))?;
    let names: Vec<String> = arches.iter().map(|a| bin_file(a, side, shared)).collect();
    let hashes = match branch_bins(branch, &commit, &names) {
        Ok(h) => h,
        Err(e) => {
            let why = if shared {
                " (baseline_bin and candidate_bin both name it, so its files are nitrolean-<arch>-A and nitrolean-<arch>-B)"
            } else {
                ""
            };
            let msg = format!("side {side}: {e:#}{why}");
            gh_append("GITHUB_STEP_SUMMARY", &format!("{msg}\n"))?;
            return Err(gh_error(&msg));
        }
    };
    let mut b = BinSide {
        commit,
        x86: String::new(),
        arm: String::new(),
    };
    for (a, h) in arches.iter().zip(hashes) {
        match *a {
            "x86_64" => b.x86 = h,
            _ => b.arm = h,
        }
    }
    Ok(b)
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

/// How the summary names a side taken from a branch: "LABEL BRANCH
/// (PREFIX)" (LABEL baseline or candidate), with each architecture's hash
/// prefix when more than one was measured; empty without a branch.
pub fn bin_desc(label: &str, branch: &str, measured: &[(&str, &str)]) -> String {
    let p = |h: &str| h.chars().take(12).collect::<String>();
    match measured {
        [] if branch.is_empty() => String::new(),
        [] => format!("{label} {branch}"),
        [(_, h)] => format!("{label} {branch} ({})", p(h)),
        _ => {
            let v: Vec<String> = measured
                .iter()
                .map(|(a, h)| format!("{a} {}", p(h)))
                .collect();
            format!("{label} {branch} ({})", v.join(", "))
        }
    }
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
    // Sides taken from a branch: their binaries' hashes as setup checked
    // them, for the architectures measured.
    let arch_in = env("ARCH");
    let mut descs = Vec::new();
    for (side, label, var) in [
        ("A", "baseline", "BASELINE_BIN"),
        ("B", "candidate", "CANDIDATE_BIN"),
    ] {
        let branch = env(var);
        let (hx, ha) = (env(&format!("{var}_X86")), env(&format!("{var}_ARM")));
        let mut measured: Vec<(&str, &str)> = Vec::new();
        if !branch.is_empty() {
            for (asked, name, runner, h) in [
                (arch_in != "arm", "x86_64", "X64", &hx),
                (arch_in != "x86", "aarch64", "ARM64", &ha),
            ] {
                if asked && !h.is_empty() {
                    measured.push((name, h));
                    bin_entries.push(format!(
                        "    {}: {}",
                        json_str(&format!("nitrolean-{runner}-{side}")),
                        json_str(h)
                    ));
                }
            }
        }
        descs.push((branch.clone(), bin_desc(label, &branch, &measured)));
    }
    let [(base_bin, base_desc), (cand_bin, cand_desc)] =
        <[_; 2]>::try_from(descs).map_err(|_| anyhow::anyhow!("two sides"))?;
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
    let pgo = format!(
        "cargo xtask pgo --repo{}",
        if env("BOLT") == "true" && cand_bin.is_empty() {
            " (B with --bolt)"
        } else {
            ""
        }
    );
    let sides_note = match (base_bin.is_empty(), cand_bin.is_empty()) {
        (true, true) => format!("{pgo}; {x86note}, {armnote}"),
        (true, false) => format!(
            "A: {pgo}, x86_64 {}, aarch64 {}; B: taken from {cand_bin} at {}",
            cpu(&x86),
            cpu(&arm),
            env("CANDIDATE_SHA")
        ),
        (false, true) => format!(
            "A: taken from {base_bin} at {}; B: {pgo}, x86_64 {}, aarch64 {}",
            env("BASE_SHA"),
            cpu(&cx86),
            cpu(&carm)
        ),
        (false, false) => format!(
            "A: taken from {base_bin} at {}; B: taken from {cand_bin} at {}",
            env("BASE_SHA"),
            env("CANDIDATE_SHA")
        ),
    };
    let note = format!(
        "{sides_note}; measuring jobs: {}; at most {peak} measuring jobs ran at once",
        env("MEASURE")
    );
    let ref_of = |branch: &str, var: &str| {
        if branch.is_empty() {
            env(var)
        } else {
            branch.to_string()
        }
    };
    let fields = [
        ("base_ref", ref_of(&base_bin, "BASE")),
        ("candidate_ref", ref_of(&cand_bin, "CANDIDATE")),
        ("base_bin", base_desc),
        ("candidate_bin", cand_desc),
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

    /// The SHA-256 of "a" and of "b", computed here.
    fn hashes() -> (String, String) {
        (crate::util::sha256_hex(b"a"), crate::util::sha256_hex(b"b"))
    }

    #[test]
    fn sums_parse() {
        let (ha, hb) = hashes();
        let t = format!(
            "{ha}  nitrolean-x86_64\n{} *./nitrolean-aarch64\r\n\n",
            hb.to_uppercase()
        );
        let s = parse_sums(&t).unwrap();
        assert_eq!(
            s,
            vec![
                ("nitrolean-x86_64".to_string(), ha.to_string()),
                ("nitrolean-aarch64".to_string(), hb.to_string()),
            ]
        );
        for bad in [
            "",
            "\n",
            "abc  nitrolean-x86_64\n",
            &format!("{ha} nitrolean-x86_64\n"),
            &format!("{ha}\tnitrolean-x86_64\n"),
            &format!("{}g  nitrolean-x86_64\n", &ha[..63]),
            &format!("{ha}  \n"),
            &format!("{ha}  dir/nitrolean-x86_64\n"),
            &format!("{ha}  nitrolean-x86_64\n{hb}  nitrolean-x86_64\n"),
        ] {
            assert!(parse_sums(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn sums_check() {
        let (ha, hb) = hashes();
        let s = parse_sums(&format!("{ha}  nitrolean-x86_64\n")).unwrap();
        assert_eq!(check_sum(&s, "nitrolean-x86_64", b"a").unwrap(), ha);
        let e = check_sum(&s, "nitrolean-x86_64", b"b")
            .unwrap_err()
            .to_string();
        assert!(e.contains(&hb) && e.contains(&ha), "{e}");
        assert!(check_sum(&s, "nitrolean-aarch64", b"a").is_err());

        use std::os::unix::fs::PermissionsExt;
        let d = std::env::temp_dir().join(format!("ab-ci-bin-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        let out = d.join("bins/nitrolean-X64-B/nitrolean");
        assert!(write_checked_bin(&s, "nitrolean-x86_64", b"b", &out).is_err());
        assert!(!out.exists());
        assert_eq!(
            write_checked_bin(&s, "nitrolean-x86_64", b"a", &out).unwrap(),
            ha
        );
        assert_eq!(fs::read(&out).unwrap(), b"a");
        assert_eq!(
            fs::metadata(&out).unwrap().permissions().mode() & 0o777,
            0o755
        );
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn bin_names() {
        let (ha, hb) = hashes();
        assert_eq!(bin_arch("X64").unwrap(), "x86_64");
        assert_eq!(bin_arch("aarch64").unwrap(), "aarch64");
        assert!(bin_arch("riscv64").is_err());
        for b in ["bins/pr-12", "a;b", "Ünï-1", "x"] {
            assert!(bin_branch_ok(b), "{b}");
        }
        for b in [
            "", "-x", "a..b", "a b", "a/", "a//b", "x.lock", "a~1", "a:b",
        ] {
            assert!(!bin_branch_ok(b), "{b}");
        }
        assert_eq!(bin_desc("candidate", "", &[]), "");
        assert_eq!(
            bin_desc("baseline", "bins", &[("x86_64", ha.as_str())]),
            format!("baseline bins ({})", &ha[..12])
        );
        assert_eq!(
            bin_desc(
                "candidate",
                "bins",
                &[("x86_64", ha.as_str()), ("aarch64", hb.as_str())]
            ),
            format!(
                "candidate bins (x86_64 {}, aarch64 {})",
                &ha[..12],
                &hb[..12]
            )
        );
    }

    #[test]
    fn bin_files() {
        assert_eq!(bin_file("x86_64", "B", false), "nitrolean-x86_64");
        assert_eq!(bin_file("aarch64", "A", false), "nitrolean-aarch64");
        assert_eq!(bin_file("aarch64", "A", true), "nitrolean-aarch64-A");
        assert_eq!(bin_file("x86_64", "B", true), "nitrolean-x86_64-B");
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
