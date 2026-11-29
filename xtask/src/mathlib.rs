//! `cargo xtask mathlib ...`: the benchmark on all of Mathlib.
//!
//!   fetch     build the NDJSON export of Mathlib v4.36.0
//!   run       time a checker on an export at several thread counts
//!
//! `fetch` clones Mathlib at the v4.36.0 tag, fetches its prebuilt .olean
//! files with `lake exe cache get` and runs the `leanexport` of the pinned
//! toolchain: about five minutes and 14 GB of memory once the cache is
//! downloaded. Needs git and elan. `run` prints one tab-separated line per
//! thread count: checker, threads, wall seconds, CPU seconds (user and
//! system), peak RSS in MiB, exit status and the checker's last line of
//! output.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail};
use clap::{Args, Subcommand, ValueEnum};

use crate::proc::run_timed;
use crate::util::{absolute, elan_install, git, log, need, nproc, output, root, sha256_file};

/// Mathlib's v4.36.0 tag.
const MATHLIB_URL: &str = "https://github.com/leanprover-community/mathlib4";
const MATHLIB_REV: &str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842";
/// The export `fetch` makes: 6,326,141,213 bytes, 112,081,718 lines.
const EXPORT_SHA256: &str = "f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec";

#[derive(Subcommand)]
pub enum Cmd {
    /// Build the NDJSON export of Mathlib v4.36.0 and check its SHA-256.
    Fetch(FetchArgs),
    /// Time a checker on an export at several thread counts.
    Run(RunArgs),
    /// Build rep25s, a dependency-closed slice of Mathlib v4.36.0
    /// (bench/mathlib/rep25s), and check its line count, size and SHA-256.
    Rep25sBuild(Rep25sArgs),
}

#[derive(Args)]
pub struct Rep25sArgs {
    /// Mathlib's checkout (cloned at v4.36.0 unless it is there).
    pub checkout: PathBuf,
    /// Where the slice goes.
    pub out: PathBuf,
}

#[derive(Args)]
pub struct FetchArgs {
    /// Where the export goes.
    pub out: PathBuf,
    /// Mathlib's checkout (default: a mathlib4 directory next to OUT).
    #[arg(long)]
    pub work: Option<PathBuf>,
}

#[derive(Clone, Copy, ValueEnum)]
enum Checker {
    Nitrolean,
    /// Reads a Susz file: give it the .susz that `susz pack --no-index` makes.
    Gruszka,
    NanoLean,
}

#[derive(Args)]
pub struct RunArgs {
    /// The export (a .susz file for gruszka).
    export: PathBuf,
    /// Thread counts (default: 1 2 4 8, and all cores if more).
    threads: Vec<usize>,
    #[arg(long, value_enum, default_value = "nitrolean")]
    checker: Checker,
    /// The checker's binary (default: target/release/nitrolean for
    /// nitrolean, else `gruszka` or `nl-fast` on PATH).
    #[arg(long)]
    bin: Option<PathBuf>,
}

pub fn main(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::Fetch(a) => fetch(a),
        Cmd::Run(a) => run(a),
        Cmd::Rep25sBuild(a) => rep25s_build(&a.checkout, &a.out),
    }
}

pub fn fetch(a: FetchArgs) -> Result<()> {
    need(
        "mathlib",
        &["git", "elan"],
        " (elan: https://github.com/leanprover/elan)",
    )?;
    let out = absolute(&a.out);
    let work = match a.work {
        Some(w) => absolute(&w),
        None => out.parent().unwrap_or(Path::new(".")).join("mathlib4"),
    };
    if !work.is_dir() {
        crate::util::run(
            Command::new("git")
                .args(["clone", "--filter=blob:none", MATHLIB_URL])
                .arg(&work),
        )?;
    }
    crate::util::run(git(&work).args(["checkout", "-q", MATHLIB_REV]))?;
    let tc = fs::read_to_string(work.join("lean-toolchain")).context("Mathlib's lean-toolchain")?;
    elan_install(tc.trim(), true)?;
    crate::util::run(
        Command::new("lake")
            .args(["exe", "cache", "get"])
            .current_dir(&work),
    )?;
    let leanexport = output(
        Command::new("elan")
            .args(["which", "leanexport"])
            .current_dir(&work),
    )?;
    let tmp = out.with_extension("ndjson.tmp");
    let f = fs::File::create(&tmp).with_context(|| format!("{}: cannot create", tmp.display()))?;
    log("mathlib", "exporting Mathlib (a few minutes)");
    crate::util::run(
        Command::new("lake")
            .arg("env")
            .arg(leanexport.trim())
            .arg("Mathlib")
            .current_dir(&work)
            .stdout(f),
    )?;
    fs::rename(&tmp, &out)?;
    let sum = sha256_file(&out)?;
    if sum != EXPORT_SHA256 {
        bail!(
            "{} has SHA-256 {sum}, expected {EXPORT_SHA256}",
            out.display()
        );
    }
    log(
        "mathlib",
        &format!("{} matches the expected SHA-256", out.display()),
    );
    Ok(())
}

fn run(a: RunArgs) -> Result<()> {
    let mut threads = a.threads;
    if threads.is_empty() {
        threads = vec![1, 2, 4, 8];
        let all = nproc();
        if all > 8 {
            threads.push(all);
        }
    }
    let bin = match (&a.bin, a.checker) {
        (Some(b), _) => b.clone(),
        (None, Checker::Nitrolean) => root().join("target/release/nitrolean"),
        (None, Checker::Gruszka) => PathBuf::from("gruszka"),
        (None, Checker::NanoLean) => PathBuf::from("nl-fast"),
    };
    let name = match a.checker {
        Checker::Nitrolean => "nitrolean",
        Checker::Gruszka => "gruszka",
        Checker::NanoLean => "nano-lean",
    };
    let out_file = std::env::temp_dir().join(format!("xtask-mathlib-{}.out", std::process::id()));
    println!("checker\tthreads\twall_s\tcpu_s\trss_mib\tstatus\tlast_line");
    for j in threads {
        let mut cmd = Command::new(&bin);
        let js = j.to_string();
        match a.checker {
            Checker::Nitrolean => cmd.arg("check").args(["-j", &js]).arg(&a.export),
            Checker::Gruszka => cmd.arg(&a.export).arg(&js),
            Checker::NanoLean => cmd.args(["-q", "-j", &js]).arg(&a.export),
        };
        let f = fs::File::create(&out_file)?;
        cmd.stdout(f.try_clone()?).stderr(Stdio::from(f));
        let o = run_timed(&mut cmd, None, false, 0, true)?;
        let text = fs::read_to_string(&out_file).unwrap_or_default();
        let last = text.lines().last().unwrap_or("").trim().to_string();
        println!(
            "{name}\t{j}\t{:.2}\t{:.1}\t{}\t{}\t{last}",
            o.wall,
            o.cpu,
            o.maxrss_kib / 1024,
            o.code
        );
    }
    let _ = fs::remove_file(&out_file);
    Ok(())
}

/// The rep25s slice (bench/mathlib/rep25s/README.md).
const REP25S_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";
const REP25S_ROOTS_SHA256: &str =
    "aa8beb3c2e868cdfcdf51f4f32c6e9d9536ebb3116fbe525ad9f4ff89022a606";
const REP25S_LINES: u64 = 6881298;
const REP25S_BYTES: u64 = 367621205;
const REP25S_SHA256: &str = "e8aff3c872ae2b052b49646047f1e6ce331f29e14c394eb4f845a3b01e47b768";

/// Clones Mathlib at v4.36.0 into `checkout` unless it is there, fetches
/// its prebuilt .olean files (`lake exe cache get`), exports the
/// declarations listed in rep25s.roots.jsonl.zst with everything they
/// depend on, and checks the result's line count, size and SHA-256 before
/// moving it to `out`. Needs elan with the toolchain, git and zstd.
pub fn rep25s_build(checkout: &Path, out: &Path) -> Result<()> {
    let recipe = root().join("bench/mathlib/rep25s");
    let checkout = absolute(checkout);
    let dest = absolute(out);
    let roots = recipe.join("rep25s.roots.jsonl.zst");
    let sum = sha256_file(&roots)?;
    if sum != REP25S_ROOTS_SHA256 {
        bail!(
            "{}: FAILED (SHA-256 {sum}, expected {REP25S_ROOTS_SHA256})",
            roots.display()
        );
    }
    if !checkout.exists() {
        if let Some(p) = checkout.parent() {
            fs::create_dir_all(p)?;
        }
        crate::util::run(
            Command::new("git")
                .args(["clone", "-q", "--depth", "1", "--branch", "v4.36.0"])
                .arg(format!("{MATHLIB_URL}.git"))
                .arg(&checkout),
        )?;
    }
    let head = output(git(&checkout).args(["rev-parse", "HEAD"]))?;
    if head.trim_end() != MATHLIB_REV {
        bail!(
            "{}: HEAD is {}, not {MATHLIB_REV}",
            checkout.display(),
            head.trim_end()
        );
    }
    let tc =
        fs::read_to_string(checkout.join("lean-toolchain")).context("Mathlib's lean-toolchain")?;
    if tc.trim_end_matches('\n') != REP25S_TOOLCHAIN {
        bail!(
            "{}: lean-toolchain is {}, not {REP25S_TOOLCHAIN}",
            checkout.display(),
            tc.trim_end()
        );
    }

    let dir = dest.parent().unwrap_or(Path::new("/")).to_path_buf();
    fs::create_dir_all(&dir)?;
    let tmp = crate::bench::TempDir::new_in(&dir, ".rep25s.")?;
    let roots_jsonl = tmp.path("roots.jsonl");
    crate::util::run(
        Command::new("zstd")
            .args(["-q", "-d", "-c"])
            .arg(&roots)
            .stdout(fs::File::create(&roots_jsonl)?),
    )?;
    let slice = tmp.path("rep25s.ndjson");
    crate::util::run(
        Command::new("lake")
            .args(["exe", "cache", "get"])
            .env("ELAN_TOOLCHAIN", REP25S_TOOLCHAIN)
            .current_dir(&checkout),
    )?;
    crate::util::run(
        Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(recipe.join("OrderedExport.lean"))
            .arg(&roots_jsonl)
            .env("ELAN_TOOLCHAIN", REP25S_TOOLCHAIN)
            .current_dir(&checkout)
            .stdout(fs::File::create(&slice)?),
    )?;
    let lines = count_lines(&slice)?;
    if lines != REP25S_LINES {
        bail!(
            "{}: {lines} lines, expected {REP25S_LINES}",
            slice.display()
        );
    }
    let bytes = fs::metadata(&slice)?.len();
    if bytes != REP25S_BYTES {
        bail!(
            "{}: {bytes} bytes, expected {REP25S_BYTES}",
            slice.display()
        );
    }
    let sum = sha256_file(&slice)?;
    if sum != REP25S_SHA256 {
        bail!(
            "{}: FAILED (SHA-256 {sum}, expected {REP25S_SHA256})",
            slice.display()
        );
    }
    println!("{}: OK", slice.display());
    fs::rename(&slice, &dest)
        .with_context(|| format!("{}: cannot move into place", dest.display()))?;
    Ok(())
}

/// The number of newlines in a file, as `wc -l`.
pub fn count_lines(path: &Path) -> Result<u64> {
    use std::io::Read;
    let mut f = fs::File::open(path).with_context(|| format!("{}: cannot open", path.display()))?;
    let mut buf = vec![0u8; 1 << 20];
    let mut n = 0u64;
    loop {
        let k = f.read(&mut buf)?;
        if k == 0 {
            return Ok(n);
        }
        n += buf[..k].iter().filter(|&&b| b == b'\n').count() as u64;
    }
}
