//! `cargo xtask mathlib-ci ...`: the steps of the Mathlib benchmark
//! (.github/actions/mathlib-bench), each reading its inputs from the
//! environment the step and the workflow set.
//!
//!   prepare          free disk space, add swap, set W (the work directory)
//!   counter          probe the instruction counters and pick one
//!   build-nitrolean  profile-guided, trained on the repository's exports,
//!                    or taken from a binary branch (NITROLEAN_BIN)
//!   build-gruszka    as the arena's checkers/gruszka.yaml
//!   build-nano-lean  as the arena's checkers/nano-lean.yaml
//!   export           the Mathlib export, or its rep25s slice
//!   slice            its first LINES_WANTED lines, and its description
//!   pack             pack it for gruszka alone
//!   rounds           the measured rounds (`cargo xtask bench measure`)
//!   profile          `cargo xtask bench profile`, where there are counters
//!   hyperfine        timing only, after the rounds
//!   summary          the job summary (`cargo xtask bench report`)

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bench::{Measure, chomp, measure, stdout_of, uname_m, warm};
use crate::ci::{df, env, gh_append, gh_error};
use crate::util::{log, root, run, sha256_file};

#[derive(clap::Subcommand)]
pub enum Cmd {
    /// Free disk space, add swap and set W; pin NITROLEAN_BIN's commit
    /// (PROFILE), GRUSZKA_WANTED's, NANO_LEAN_WANTED's and
    /// LEAN4LEAN_WANTED's.
    Prepare,
    /// Probe the counters and pick one (WANTED, SLICE, LINES_WANTED).
    Counter,
    /// Build nitrolean (FLAGS), or fetch it from NITROLEAN_BIN.
    BuildNitrolean,
    /// Build susz and gruszka (FLAGS, GRUSZKA_*, SUSZ_VERSION, INIT_SUSZ_*,
    /// or the release prepare pinned).
    BuildGruszka,
    /// Build nano-lean (NANO_LEAN_*, or the release prepare pinned).
    BuildNanoLean,
    /// Build lean4lean (LEAN4LEAN_*, or the ref prepare pinned); after
    /// elan.
    BuildLean4lean,
    /// Install the Lean toolchain whose leanchecker runs
    /// (LEANCHECKER_TOOLCHAIN or LEANCHECKER_WANTED); after elan.
    InstallLeanchecker,
    /// Fetch the Mathlib export or build the rep25s slice (SLICE).
    Export,
    /// Take the first LINES_WANTED lines and describe the input.
    Slice,
    /// Pack the input for gruszka alone.
    Pack,
    /// The measured rounds (ROUNDS, COUNTER).
    Rounds,
    /// Profile nitrolean and gruszka where there are counters (COUNTER).
    Profile,
    /// Time the commands with hyperfine (RUNS).
    Hyperfine,
    /// Write the job summary; exits 1 if a run did not accept.
    Summary,
}

pub fn main(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::Prepare => prepare(),
        Cmd::Counter => counter(),
        Cmd::BuildNitrolean => build_nitrolean(),
        Cmd::BuildGruszka => build_gruszka(),
        Cmd::BuildNanoLean => build_nano_lean(),
        Cmd::BuildLean4lean => build_lean4lean(),
        Cmd::InstallLeanchecker => install_leanchecker(),
        Cmd::Export => export(),
        Cmd::Slice => slice(),
        Cmd::Pack => pack(),
        Cmd::Rounds => rounds(),
        Cmd::Profile => profile(),
        Cmd::Hyperfine => hyperfine(),
        Cmd::Summary => summary(),
    }
}

fn w() -> PathBuf {
    PathBuf::from(env("W"))
}

fn runner_temp() -> PathBuf {
    PathBuf::from(env("RUNNER_TEMP"))
}

fn input() -> PathBuf {
    PathBuf::from(env("IN"))
}

fn nitrolean() -> PathBuf {
    root().join("target/release/nitrolean")
}

/// The binary branch nitrolean is taken from (NITROLEAN_BIN), or "".
fn bin_branch() -> String {
    env("NITROLEAN_BIN").trim().to_string()
}

/// With a binary branch, fails if profile is asked for too, and pins the
/// branch's commit now (NITROLEAN_BIN_COMMIT, for build-nitrolean).
fn pin_bin_branch(branch: &str, profile: &str) -> Result<()> {
    if profile == "true" {
        return Err(gh_error(&format!(
            "profile=true cannot be used with nitrolean_bin ({branch}): a stripped binary has no symbols to profile by"
        )));
    }
    if !crate::ab_ci::bin_branch_ok(branch) {
        return Err(gh_error(&format!("bad branch name {branch}")));
    }
    let out = crate::util::output(Command::new("git").args([
        "ls-remote",
        "origin",
        &format!("refs/heads/{branch}"),
    ]))?;
    let commit =
        ls_remote_commit(&out, branch).ok_or_else(|| gh_error(&format!("no branch {branch}")))?;
    println!("nitrolean from {branch} at {commit}");
    gh_append("GITHUB_ENV", &format!("NITROLEAN_BIN_COMMIT={commit}"))
}

/// The commit `git ls-remote` gives for `refs/heads/BRANCH`, if any.
fn ls_remote_commit(out: &str, branch: &str) -> Option<String> {
    let want = format!("refs/heads/{branch}");
    out.lines().find_map(|l| {
        let (c, r) = l.split_once('\t')?;
        (r.trim() == want && c.len() == 40 && c.bytes().all(|b| b.is_ascii_hexdigit()))
            .then(|| c.to_string())
    })
}

/// The gruszka releases whose susz differs from the workflow's
/// SUSZ_VERSION, as the arena's checkers/gruszka.yaml builds them (tag,
/// susz version, arena commit). Init (INIT_SUSZ_*) is the same for all.
const GRUSZKA_SUSZ: [(&str, &str, &str); 1] = [(
    "v0.2.7",
    "0.5.1",
    "ad8a3d8d837a08ef56b672c1782d82755a177b24",
)];

/// The gruszka build: tag, commit and susz version. The workflow's
/// GRUSZKA_TAG, GRUSZKA_REV and SUSZ_VERSION, unless prepare pinned another
/// release (GRUSZKA_PIN_TAG, GRUSZKA_PIN_REV, GRUSZKA_PIN_SUSZ).
struct Gruszka {
    tag: String,
    rev: String,
    susz: String,
}

fn gruszka() -> Gruszka {
    let pick = |pin: &str, dflt: &str| {
        let v = env(pin);
        if v.is_empty() { env(dflt) } else { v }
    };
    Gruszka {
        tag: pick("GRUSZKA_PIN_TAG", "GRUSZKA_TAG"),
        rev: pick("GRUSZKA_PIN_REV", "GRUSZKA_REV"),
        susz: pick("GRUSZKA_PIN_SUSZ", "SUSZ_VERSION"),
    }
}

/// Resolves a release tag of the checker NAME at URL to its commit now,
/// or fails if the tag is malformed or not there.
fn resolve_tag(name: &str, url: &str, tag: &str) -> Result<String> {
    let ok = !tag.starts_with('-')
        && Command::new("git")
            .args(["check-ref-format", &format!("refs/tags/{tag}")])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .is_ok_and(|s| s.success());
    if !ok {
        return Err(gh_error(&format!("bad {name} tag {tag}")));
    }
    let out = crate::util::output(Command::new("git").args([
        "ls-remote",
        url,
        &format!("refs/tags/{tag}"),
        &format!("refs/tags/{tag}^{{}}"),
    ]))?;
    ls_remote_tag_commit(&out, tag)
        .ok_or_else(|| gh_error(&format!("no {name} tag {tag} at {url}")))
}

/// The nano-lean build: tag and commit. The workflow's NANO_LEAN_TAG and
/// NANO_LEAN_REV, unless prepare pinned another release (NANO_LEAN_PIN_TAG,
/// NANO_LEAN_PIN_REV).
struct NanoLean {
    tag: String,
    rev: String,
}

fn nano_lean() -> NanoLean {
    let pick = |pin: &str, dflt: &str| {
        let v = env(pin);
        if v.is_empty() { env(dflt) } else { v }
    };
    NanoLean {
        tag: pick("NANO_LEAN_PIN_TAG", "NANO_LEAN_TAG"),
        rev: pick("NANO_LEAN_PIN_REV", "NANO_LEAN_REV"),
    }
}

/// With a nano-lean tag asked for (NANO_LEAN_WANTED), resolves it now to
/// its commit at NANO_LEAN_URL and pins it (NANO_LEAN_PIN_*, for
/// build-nano-lean and the summary).
fn pin_nano_lean(tag: &str) -> Result<()> {
    let rev = resolve_tag("nano-lean", &env("NANO_LEAN_URL"), tag)?;
    println!("nano-lean {tag} at {rev}");
    gh_append("GITHUB_ENV", &format!("NANO_LEAN_PIN_TAG={tag}"))?;
    gh_append("GITHUB_ENV", &format!("NANO_LEAN_PIN_REV={rev}"))
}

/// The lean4lean build: the ref asked for and its commit. The workflow's
/// LEAN4LEAN_REF and LEAN4LEAN_REV, unless prepare pinned another ref
/// (LEAN4LEAN_PIN_REF, LEAN4LEAN_PIN_REV).
struct Lean4lean {
    r#ref: String,
    rev: String,
}

fn lean4lean() -> Lean4lean {
    let pick = |pin: &str, dflt: &str| {
        let v = env(pin);
        if v.is_empty() { env(dflt) } else { v }
    };
    Lean4lean {
        r#ref: pick("LEAN4LEAN_PIN_REF", "LEAN4LEAN_REF"),
        rev: pick("LEAN4LEAN_PIN_REV", "LEAN4LEAN_REV"),
    }
}

/// A full commit hash.
fn is_commit(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// The commit `git ls-remote` gives for a branch or tag named NAME: the
/// branch first, then the tag (peeled for an annotated one).
fn ls_remote_ref_commit(out: &str, name: &str) -> Option<String> {
    ls_remote_commit(out, name).or_else(|| ls_remote_tag_commit(out, name))
}

/// With a lean4lean ref asked for (LEAN4LEAN_WANTED: a branch, a tag or a
/// full commit hash), resolves it now to its commit at LEAN4LEAN_URL and
/// pins it (LEAN4LEAN_PIN_*, for build-lean4lean and the summary).
/// lean4lean publishes no releases; the arena builds it from a commit of
/// its `arena` branch.
fn pin_lean4lean(r: &str) -> Result<()> {
    let url = env("LEAN4LEAN_URL");
    let rev = if is_commit(r) {
        r.to_ascii_lowercase()
    } else {
        let ok = !r.starts_with('-')
            && Command::new("git")
                .args(["check-ref-format", &format!("refs/heads/{r}")])
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success());
        if !ok {
            return Err(gh_error(&format!("bad lean4lean ref {r}")));
        }
        let out = crate::util::output(Command::new("git").args([
            "ls-remote",
            &url,
            &format!("refs/heads/{r}"),
            &format!("refs/tags/{r}"),
            &format!("refs/tags/{r}^{{}}"),
        ]))?;
        ls_remote_ref_commit(&out, r)
            .ok_or_else(|| gh_error(&format!("no lean4lean branch or tag {r} at {url}")))?
    };
    println!("lean4lean {r} at {rev}");
    gh_append("GITHUB_ENV", &format!("LEAN4LEAN_PIN_REF={r}"))?;
    gh_append("GITHUB_ENV", &format!("LEAN4LEAN_PIN_REV={rev}"))
}

/// With a gruszka tag asked for (GRUSZKA_WANTED), resolves it now to its
/// commit at GRUSZKA_URL and pins it with its susz version
/// (GRUSZKA_PIN_*, for build-gruszka and the summary).
fn pin_gruszka(tag: &str) -> Result<()> {
    let rev = resolve_tag("gruszka", &env("GRUSZKA_URL"), tag)?;
    let susz = match GRUSZKA_SUSZ.iter().find(|(t, _, _)| *t == tag) {
        Some((_, v, arena)) => {
            println!("susz {v}, as the arena's checkers/gruszka.yaml at {arena}");
            v.to_string()
        }
        None if tag == env("GRUSZKA_TAG") => env("SUSZ_VERSION"),
        None => {
            let v = env("SUSZ_VERSION");
            println!(
                "::warning::gruszka {tag}: no susz version known for it; susz {v} (SUSZ_VERSION) and the workflow's init.susz"
            );
            v
        }
    };
    println!("gruszka {tag} at {rev}");
    gh_append("GITHUB_ENV", &format!("GRUSZKA_PIN_TAG={tag}"))?;
    gh_append("GITHUB_ENV", &format!("GRUSZKA_PIN_REV={rev}"))?;
    gh_append("GITHUB_ENV", &format!("GRUSZKA_PIN_SUSZ={susz}"))
}

/// The commit `git ls-remote` gives for `refs/tags/TAG`: the peeled
/// `refs/tags/TAG^{}` for an annotated tag, else the tag's own.
fn ls_remote_tag_commit(out: &str, tag: &str) -> Option<String> {
    let find = |want: String| {
        out.lines().find_map(|l| {
            let (c, r) = l.split_once('\t')?;
            (r.trim() == want && c.len() == 40 && c.bytes().all(|b| b.is_ascii_hexdigit()))
                .then(|| c.to_string())
        })
    };
    find(format!("refs/tags/{tag}^{{}}")).or_else(|| find(format!("refs/tags/{tag}")))
}

fn prepare() -> Result<()> {
    let branch = bin_branch();
    if !branch.is_empty() {
        pin_bin_branch(&branch, &env("PROFILE"))?;
    }
    let tag = env("GRUSZKA_WANTED").trim().to_string();
    if !tag.is_empty() {
        pin_gruszka(&tag)?;
    }
    let tag = env("NANO_LEAN_WANTED").trim().to_string();
    if !tag.is_empty() {
        pin_nano_lean(&tag)?;
    }
    let r = env("LEAN4LEAN_WANTED").trim().to_string();
    if !r.is_empty() {
        pin_lean4lean(&r)?;
    }
    let on = pick_checkers(&env("EXTRA_CHECKERS"), full_mathlib(), &further_names())
        .map_err(|e| gh_error(&format!("extra_checkers: {e}")))?;
    println!(
        "further checkers: {}",
        if on.is_empty() {
            "none".to_string()
        } else {
            on.join(", ")
        }
    );
    gh_append("GITHUB_ENV", &format!("CHECKERS_ON={}", on.join(",")))?;
    let w = PathBuf::from(env("HOME")).join("bench");
    gh_append("GITHUB_ENV", &format!("W={}", w.display()))?;
    crate::ci::free_disk(true)?;
    fs::create_dir_all(&w)?;
    Ok(())
}

fn counter() -> Result<()> {
    let t = runner_temp();
    let md = crate::bench::probe(&t.join("counter"))?;
    fs::write(t.join("probe.md"), &md)?;
    print!("{md}");
    let probed = fs::read_to_string(t.join("counter"))?
        .trim_end()
        .to_string();
    let wanted = env("WANTED");
    let mut counter = if wanted == "auto" {
        probed.clone()
    } else {
        wanted.clone()
    };
    let notes = t.join("counter-notes.md");
    fs::write(&notes, "")?;
    gh_append("GITHUB_ENV", &format!("COUNTER_NOTES={}", notes.display()))?;
    let note = |s: &str| -> Result<()> {
        let mut f = fs::OpenOptions::new().append(true).open(&notes)?;
        use std::io::Write;
        writeln!(f, "{s}")?;
        Ok(())
    };
    // perf asked for on a runner whose perf cannot count (no hardware
    // counters, as on some AMD EPYC VMs): no count, rather than runs that
    // fail. instructions:u will do for perf-u.
    match (counter.as_str(), probed.as_str()) {
        ("perf", "perf") | ("perf-u", "perf") | ("perf-u", "perf-u") => {}
        ("perf", _) | ("perf-u", _) => {
            note(&format!(
                "- `{counter}` was asked for, but `perf stat` cannot count instructions on this runner (the table below): no instruction counts."
            ))?;
            counter = "none".into();
        }
        _ => {}
    }
    // Under cachegrind a full Mathlib run would not end within the job's
    // time limit: auto takes it only for a slice.
    if wanted == "auto"
        && counter == "cachegrind"
        && env("SLICE") == "full"
        && env("LINES_WANTED").is_empty()
    {
        note(
            "- This runner has no hardware instruction counters that `perf stat` can read (the table below), and cachegrind would not end within the time limit on all of Mathlib: no instruction counts.",
        )?;
        counter = "none".into();
    }
    // valgrind runs neither AVX-512 nor SVE code: under cachegrind, build
    // for x86-64-v3 or generic aarch64 instead of the machine's own
    // instruction set.
    let mut flags = "-C target-cpu=native".to_string();
    if counter == "cachegrind" {
        flags = if uname_m() == "x86_64" {
            "-C target-cpu=x86-64-v3".into()
        } else {
            String::new()
        };
    }
    gh_append("GITHUB_ENV", &format!("COUNTER={counter}\nFLAGS={flags}"))?;
    println!("counter: {counter}; rustc flags: {flags}");
    Ok(())
}

/// Profile-guided, trained on the exports in the repository, as for the
/// arena (bench/arena/nitrolean.yaml). With NITROLEAN_BIN, the binary for
/// this machine is fetched from that branch instead, at the commit prepare
/// pinned (`ab_ci::fetch_bin`: fails if the branch has moved or the
/// SHA-256 does not match SHA256SUMS); its SHA-256 goes to
/// NITROLEAN_BIN_SHA256 for the summary.
fn build_nitrolean() -> Result<()> {
    let branch = bin_branch();
    if !branch.is_empty() {
        let commit = env("NITROLEAN_BIN_COMMIT");
        if commit.is_empty() {
            return Err(gh_error(&format!(
                "nitrolean_bin {branch}: no pinned commit (prepare sets NITROLEAN_BIN_COMMIT)"
            )));
        }
        let h = crate::ab_ci::fetch_bin(&branch, &commit, &env("RUNNER_ARCH"), &nitrolean())?;
        gh_append("GITHUB_ENV", &format!("NITROLEAN_BIN_SHA256={h}"))?;
        return run(Command::new(nitrolean()).arg("--version"));
    }
    crate::pgo::main(crate::ci::parse_args(&[
        "--repo".into(),
        format!("--rustflags={}", env("FLAGS")),
    ])?)?;
    run(Command::new(nitrolean()).arg("--version"))
}

/// The environment `mise env` gives in the repository (its Rust toolchain).
fn mise_env() -> Result<HashMap<String, String>> {
    let ws = std::env::var("GITHUB_WORKSPACE")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root());
    let out = crate::util::output(
        Command::new("mise")
            .arg("-C")
            .arg(&ws)
            .args(["env", "--json"]),
    )?;
    let v: serde_json::Value = serde_json::from_str(&out).context("mise env --json")?;
    Ok(v.as_object()
        .map(|o| {
            o.iter()
                .filter_map(|(k, v)| v.as_str().map(|s| (k.clone(), s.to_string())))
                .collect()
        })
        .unwrap_or_default())
}

fn clone_at(url: &str, tag: &str, rev: &str, dir: &Path) -> Result<()> {
    run(Command::new("git")
        .args(["clone", "-q", "--depth", "1", "--branch", tag, url])
        .arg(dir))?;
    let head = crate::util::output(crate::util::git(dir).args(["rev-parse", "HEAD"]))?;
    if head.trim_end() != rev {
        bail!("{}: HEAD is {}, not {rev}", dir.display(), head.trim_end());
    }
    Ok(())
}

/// As the arena's checkers/gruszka.yaml: susz from crates.io, gruszka
/// built with its own PGO script, trained on Init, with the repository's
/// Rust toolchain.
fn build_gruszka() -> Result<()> {
    let menv = mise_env()?;
    let g = w().join("gruszka");
    let gr = gruszka();
    println!("gruszka {} at {}, susz {}", gr.tag, gr.rev, gr.susz);
    clone_at(&env("GRUSZKA_URL"), &gr.tag, &gr.rev, &g)?;
    let flags = env("FLAGS");
    run(Command::new("cargo")
        .args([
            "install",
            "susz",
            "--version",
            &gr.susz,
            "--locked",
            "--root",
        ])
        .arg(g.join(".susz"))
        .envs(&menv)
        .env("RUSTFLAGS", &flags)
        .current_dir(&g))?;
    let init = g.join("init.susz");
    run(Command::new("curl")
        .args(["-sSfL", "-o"])
        .arg(&init)
        .arg(env("INIT_SUSZ_URL")))?;
    let sum = sha256_file(&init)?;
    let want = env("INIT_SUSZ_SHA256");
    if sum != want {
        bail!("init.susz: FAILED (SHA-256 {sum}, expected {want})");
    }
    println!("init.susz: OK");
    run(Command::new(g.join("scripts/build-pgo.sh"))
        .arg(&init)
        .envs(&menv)
        .env("FLAGS", &flags)
        .current_dir(&g))?;
    fs::remove_file(&init)?;
    let _ = fs::remove_dir_all(g.join("target/pgo"));
    Ok(())
}

/// As the arena's checkers/nano-lean.yaml: its own PGO script (trained on
/// Init, with -C target-cpu=native), with the Rust toolchain its
/// rust-toolchain.toml names.
fn build_nano_lean() -> Result<()> {
    let menv = mise_env()?;
    let n = w().join("nano-lean");
    let nr = nano_lean();
    println!("nano-lean {} at {}", nr.tag, nr.rev);
    clone_at(&env("NANO_LEAN_URL"), &nr.tag, &nr.rev, &n)?;
    // Releases before v0.4.2 have no PGO script; the arena built them
    // otherwise.
    if !n.join("scripts/pgo.sh").is_file() {
        return Err(gh_error(&format!(
            "nano-lean {}: no scripts/pgo.sh (releases from v0.4.2 on have it)",
            nr.tag
        )));
    }
    let cmd = |p: &dyn AsRef<std::ffi::OsStr>| {
        let mut c = Command::new(p);
        c.envs(&menv).env_remove("RUSTUP_TOOLCHAIN").current_dir(&n);
        c
    };
    // The toolchain rust-toolchain.toml names, with llvm-tools.
    run(cmd(&"rustup").args(["toolchain", "install"]))?;
    run(&mut cmd(&n.join("scripts/pgo.sh")))?;
    let _ = fs::remove_dir_all(n.join("target/pgo-data"));
    run(Command::new("ls")
        .arg("-l")
        .arg(n.join("target/release/nl-fast")))
}

/// Clones URL at the commit REV alone (a branch, tag or commit may name it).
fn clone_rev(url: &str, rev: &str, dir: &Path) -> Result<()> {
    run(Command::new("git").args(["init", "-q"]).arg(dir))?;
    run(crate::util::git(dir).args(["fetch", "-q", "--depth", "1", url, rev]))?;
    run(crate::util::git(dir).args(["checkout", "-q", "FETCH_HEAD"]))?;
    let head = crate::util::output(crate::util::git(dir).args(["rev-parse", "HEAD"]))?;
    if head.trim_end() != rev {
        bail!("{}: HEAD is {}, not {rev}", dir.display(), head.trim_end());
    }
    Ok(())
}

fn lean4lean_bin() -> PathBuf {
    w().join("lean4lean/.lake/build/bin/lean4lean")
}

/// As the arena's checkers/lean4lean.yaml: `lake build lean4lean` with the
/// toolchain its lean-toolchain names (elan installs it).
fn build_lean4lean() -> Result<()> {
    if !checker_on("lean4lean") {
        println!("lean4lean does not run (extra_checkers)");
        return Ok(());
    }
    let l = w().join("lean4lean");
    let lr = lean4lean();
    println!("lean4lean {} at {}", lr.r#ref, lr.rev);
    clone_rev(&env("LEAN4LEAN_URL"), &lr.rev, &l)?;
    run(Command::new("lake")
        .args(["build", "lean4lean"])
        .current_dir(&l))?;
    run(Command::new("ls").arg("-l").arg(lean4lean_bin()))
}

/// Whether the input is all of Mathlib (slice full, no line limit).
fn full_mathlib() -> bool {
    env("SLICE") == "full" && env("LINES_WANTED").is_empty()
}

/// The checkers that can run besides nitrolean, nano-lean and gruszka.
fn further_names() -> Vec<&'static str> {
    vec!["lean4lean", "leanchecker"]
}

/// The further checkers that run, from EXTRA_CHECKERS (names separated by
/// commas or spaces, `all` or `none`); empty: none on all of Mathlib, all
/// on a slice.
fn pick_checkers(asked: &str, full: bool, names: &[&'static str]) -> Result<Vec<&'static str>> {
    let asked: Vec<&str> = asked
        .split([',', ' '])
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if asked.is_empty() {
        return Ok(if full { Vec::new() } else { names.to_vec() });
    }
    if asked == ["all"] {
        return Ok(names.to_vec());
    }
    if asked == ["none"] {
        return Ok(Vec::new());
    }
    let mut on = Vec::new();
    for a in asked {
        let Some(n) = names.iter().find(|n| **n == a) else {
            bail!(
                "unknown checker {a} (known: {}, all, none)",
                names.join(", ")
            );
        };
        if !on.contains(n) {
            on.push(*n);
        }
    }
    Ok(on)
}

/// Whether the further checker NAME runs (CHECKERS_ON, which prepare sets).
fn checker_on(name: &str) -> bool {
    env("CHECKERS_ON").split(',').any(|n| n == name)
}

/// The Lean toolchain whose leanchecker runs: LEANCHECKER_WANTED, or the
/// workflow's LEANCHECKER_TOOLCHAIN.
fn leanchecker_toolchain() -> String {
    let v = env("LEANCHECKER_WANTED").trim().to_string();
    if v.is_empty() {
        env("LEANCHECKER_TOOLCHAIN")
    } else {
        v
    }
}

/// An elan toolchain name such as leanprover/lean4:v4.36.0.
fn toolchain_ok(t: &str) -> bool {
    !t.is_empty()
        && !t.starts_with('-')
        && t.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._:/-+".contains(&b))
}

fn leanchecker_dir() -> PathBuf {
    w().join("leanchecker")
}

/// As the arena's checkers/official.yaml: a directory whose lean-toolchain
/// names the toolchain, which elan installs; its leanchecker
/// (`leanchecker --from-export`, Lean v4.35.0 and later) is found with
/// `elan which` and written to LEANCHECKER for the runs.
fn install_leanchecker() -> Result<()> {
    if !checker_on("leanchecker") {
        println!("leanchecker does not run (extra_checkers)");
        return Ok(());
    }
    let t = leanchecker_toolchain();
    if !toolchain_ok(&t) {
        return Err(gh_error(&format!("bad Lean toolchain {t}")));
    }
    let d = leanchecker_dir();
    fs::create_dir_all(&d)?;
    fs::write(d.join("lean-toolchain"), format!("{t}\n"))?;
    run(Command::new("lean").arg("--version").current_dir(&d))?;
    let bin = crate::util::output(
        Command::new("elan")
            .args(["which", "leanchecker"])
            .current_dir(&d),
    )
    .map_err(|e| gh_error(&format!("{t}: no leanchecker ({e:#})")))?;
    let bin = bin.trim().to_string();
    println!("leanchecker of {t}: {bin}");
    gh_append("GITHUB_ENV", &format!("LEANCHECKER={bin}"))
}

/// Whether lean4lean and leanchecker, single-threaded and some 30 times
/// slower than nitrolean on Mathlib, run in the first round only (and not
/// under hyperfine): on all of Mathlib.
fn slow_once() -> bool {
    full_mathlib()
}

/// Checked against the export's SHA-256; Mathlib's checkout and build cache
/// are removed afterwards for disk space.
fn export() -> Result<()> {
    let w = w();
    let t = std::time::Instant::now();
    if env("SLICE") == "rep25s" {
        crate::mathlib::rep25s_build(&w.join("mathlib4"), &w.join("mathlib.ndjson"))?;
    } else {
        crate::mathlib::fetch(crate::mathlib::FetchArgs {
            out: w.join("mathlib.ndjson"),
            work: None,
        })?;
    }
    log("export", &format!("{:.1} s", t.elapsed().as_secs_f64()));
    let _ = fs::remove_dir_all(w.join("mathlib4"));
    let _ = fs::remove_dir_all(PathBuf::from(env("HOME")).join(".cache/mathlib"));
    df(&["/"], true);
    Ok(())
}

fn slice() -> Result<()> {
    let w = w();
    let mut input = w.join("mathlib.ndjson");
    let lines = env("LINES_WANTED");
    if !lines.is_empty() {
        let n: u64 = lines.parse().with_context(|| format!("lines: {lines}"))?;
        let s = w.join("slice.ndjson");
        crate::ab_ci::head_lines(&input, &s, n)?;
        fs::remove_file(&input)?;
        input = s;
    }
    gh_append("GITHUB_ENV", &format!("IN={}", input.display()))?;
    let slice = env("SLICE");
    let which = if slice == "full" {
        "all of it".to_string()
    } else {
        format!("the {slice} slice")
    };
    let md = format!(
        "export: Mathlib v4.36.0, {which}, {} lines\n({} lines, {} bytes, SHA-256 `{}`)\n",
        if lines.is_empty() { "all" } else { &lines },
        crate::mathlib::count_lines(&input)?,
        fs::metadata(&input)?.len(),
        sha256_file(&input)?
    );
    print!("{md}");
    fs::write(runner_temp().join("input.md"), md)?;
    Ok(())
}

fn pack() -> Result<()> {
    let w = w();
    let t = std::time::Instant::now();
    run(Command::new(w.join("gruszka/.susz/bin/susz"))
        .args(["pack", "--no-index"])
        .arg(input())
        .arg(w.join("in.susz")))?;
    log("susz pack", &format!("{:.1} s", t.elapsed().as_secs_f64()));
    run(Command::new("ls").arg("-l").arg(w.join("in.susz")))
}

/// Round by round, nitrolean, nano-lean and gruszka alternate. Under
/// cachegrind only the first round counts (an extra run each); perf counts
/// every run.
fn rounds() -> Result<()> {
    let w = w();
    let out = runner_temp().join("mathlib-bench.tsv");
    let input = env("IN");
    let nl = nitrolean().display().to_string();
    let nf = w
        .join("nano-lean/target/release/nl-fast")
        .display()
        .to_string();
    let g = w.join("gruszka");
    let gbin = g.join("target/release/gruszka").display().to_string();
    let susz = w.join("in.susz");
    let notes_s = env("COUNTER_NOTES");
    let notes = (!notes_s.is_empty()).then(|| PathBuf::from(&notes_s));
    let rounds: u32 = env("ROUNDS").parse().context("ROUNDS")?;
    let first = env("COUNTER");
    for round in 1..=rounds {
        let counter = if round > 1 && first == "cachegrind" {
            "none".to_string()
        } else {
            first.clone()
        };
        let r = round.to_string();
        let one =
            |name: &str, cmd: String, dir: Option<&Path>, tmpdir: Option<&Path>| -> Result<()> {
                warm(&[Path::new(&input), &susz]);
                measure(&Measure {
                    name,
                    out: &out,
                    cmd: &cmd,
                    counter: &counter,
                    round: &r,
                    notes: notes.as_deref(),
                    dir,
                    tmpdir,
                })
            };
        // nano-lean from W, where no nano-lean.toml sets options; gruszka
        // from its checkout, with its temporary files in W.
        one(
            "nitrolean -j1",
            format!("{nl} check -j 1 '{input}'"),
            None,
            None,
        )?;
        one(
            "nano-lean -j1",
            format!("'{nf}' -q -j 1 '{input}'"),
            Some(&w),
            None,
        )?;
        one(
            "gruszka (susz pack + 1 worker)",
            format!("scripts/arena-run '{input}' 1"),
            Some(&g),
            Some(&w),
        )?;
        one(
            "nitrolean -j4",
            format!("{nl} check -j 4 '{input}'"),
            None,
            None,
        )?;
        one(
            "nano-lean -j4",
            format!("'{nf}' -q -j 4 '{input}'"),
            Some(&w),
            None,
        )?;
        one(
            "gruszka (susz pack + 4 workers)",
            format!("scripts/arena-run '{input}' 4"),
            Some(&g),
            Some(&w),
        )?;
        one(
            "gruszka alone (4 workers)",
            format!("'{gbin}' '{}' 4", susz.display()),
            None,
            None,
        )?;
        if round == 1 || !slow_once() {
            if checker_on("lean4lean") {
                one(
                    "lean4lean",
                    format!("'{}' --import '{input}'", lean4lean_bin().display()),
                    None,
                    None,
                )?;
            }
            if checker_on("leanchecker") {
                one(
                    "leanchecker",
                    format!("'{}' --from-export '{input}'", env("LEANCHECKER")),
                    Some(&leanchecker_dir()),
                    None,
                )?;
            }
        }
    }
    Ok(())
}

/// Where the cycles go, for nitrolean and gruszka, in extra, untimed runs
/// after the rounds. It needs hardware counters (the perf or perf-u
/// counter).
fn profile() -> Result<()> {
    let t = runner_temp();
    let p = t.join("profile.txt");
    let counter = env("COUNTER");
    if counter != "perf" && counter != "perf-u" {
        let msg =
            format!("No profile: this runner has no instruction counters (counter: {counter}).\n");
        print!("{msg}");
        fs::write(&p, msg)?;
        return Ok(());
    }
    crate::bench_profile::profile(&p, &t.join("profile"), &input(), &w(), &nitrolean())?;
    print!("{}", fs::read_to_string(&p)?);
    Ok(())
}

/// Timing only, after the rounds: a pinned hyperfine (the summary reads its
/// JSON), in two groups, one thread or worker and four.
fn hyperfine() -> Result<()> {
    let w = w();
    let t = runner_temp();
    run(Command::new("cargo")
        .args([
            "install",
            "hyperfine",
            "--version",
            "1.18.0",
            "--locked",
            "--root",
        ])
        .arg(w.join("hyperfine")))?;
    let hf = w.join("hyperfine/bin/hyperfine");
    let runs = env("RUNS");
    let input = env("IN");
    let nl = nitrolean().display().to_string();
    let wd = w.display().to_string();
    let g = format!("env TMPDIR='{wd}' '{wd}/gruszka/scripts/arena-run' '{input}'");
    let nf = format!("{wd}/nano-lean/target/release/nl-fast");
    let group = |n: &str, cmds: &[(&str, String)]| -> Result<()> {
        let mut c = Command::new(&hf);
        c.args([
            "--warmup",
            "1",
            "--runs",
            &runs,
            "--style",
            "basic",
            "--export-markdown",
        ])
        .arg(t.join(format!("hyperfine-{n}.md")))
        .arg("--export-json")
        .arg(t.join(format!("hyperfine-{n}.json")));
        for (name, cmd) in cmds {
            c.arg("-n").arg(name).arg(cmd);
        }
        // From W, where no nano-lean.toml sets options.
        run(c.current_dir(&w))
    };
    group(
        "1",
        &[
            ("nitrolean -j1", format!("{nl} check -j 1 '{input}'")),
            ("nano-lean -j1", format!("'{nf}' -q -j 1 '{input}'")),
            ("gruszka (susz pack + 1 worker)", format!("{g} 1")),
        ]
        .into_iter()
        .chain((checker_on("lean4lean") && !slow_once()).then(|| {
            (
                "lean4lean",
                format!("'{}' --import '{input}'", lean4lean_bin().display()),
            )
        }))
        .chain((checker_on("leanchecker") && !slow_once()).then(|| {
            (
                "leanchecker",
                format!("'{}' --from-export '{input}'", env("LEANCHECKER")),
            )
        }))
        .collect::<Vec<_>>(),
    )?;
    group(
        "4",
        &[
            ("nitrolean -j4", format!("{nl} check -j 4 '{input}'")),
            ("nano-lean -j4", format!("'{nf}' -q -j 4 '{input}'")),
            ("gruszka (susz pack + 4 workers)", format!("{g} 4")),
            (
                "gruszka alone (4 workers)",
                format!("'{wd}/gruszka/target/release/gruszka' '{wd}/in.susz' 4"),
            ),
        ],
    )
}

/// A number as jq prints `x * 1000 | round / 1000`.
fn ms3(x: f64) -> String {
    format!("{}", (x * 1000.0).round() / 1000.0)
}

/// The rows of a hyperfine JSON export, with each median over the
/// smallest of its group.
pub fn hyperfine_rows(json: &str) -> Result<String> {
    let v: serde_json::Value = serde_json::from_str(json)?;
    let results = v["results"].as_array().context("no results")?;
    let f = |r: &serde_json::Value, k: &str| r[k].as_f64().unwrap_or(0.0);
    let best = results
        .iter()
        .map(|r| f(r, "median"))
        .fold(f64::INFINITY, f64::min);
    let mut s = String::new();
    for r in results {
        s.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |\n",
            r["command"].as_str().unwrap_or(""),
            r["times"].as_array().map(|a| a.len()).unwrap_or(0),
            ms3(f(r, "mean")),
            ms3(f(r, "stddev")),
            ms3(f(r, "median")),
            ms3(f(r, "min")),
            ms3(f(r, "max")),
            ms3(f(r, "median") / best)
        ));
    }
    Ok(s)
}

fn summary() -> Result<()> {
    let t = runner_temp();
    let out = t.join("mathlib-bench.tsv");
    if !out.is_file() {
        return Err(crate::util::exit_with(1, ""));
    }
    let mut ok = true;
    let mut s = String::new();
    s.push_str(&format!(
        "## Mathlib v4.36.0 on {} ({})\n\n",
        uname_m(),
        env("RUNNER_LABEL")
    ));
    s.push_str(&fs::read_to_string(t.join("input.md")).unwrap_or_default());
    s.push('\n');
    let branch = bin_branch();
    let nl = if branch.is_empty() {
        let head = chomp(&stdout_of(Command::new("git").args([
            "rev-parse",
            "--short",
            "HEAD",
        ])))
        .to_string();
        format!("nitrolean `{head}`")
    } else {
        let h = env("NITROLEAN_BIN_SHA256");
        let arch = uname_m();
        let m = [(arch.as_str(), h.as_str())];
        crate::ab_ci::bin_desc(
            "nitrolean from",
            &branch,
            if h.is_empty() { &[] } else { &m },
        )
    };
    let short = |v: &str| v.chars().take(12).collect::<String>();
    let gr = gruszka();
    let nr = nano_lean();
    s.push_str(&format!(
        "{nl}, nano-lean {} `{}`, gruszka {} `{}`, susz {};\n",
        nr.tag,
        short(&nr.rev),
        gr.tag,
        short(&gr.rev),
        gr.susz
    ));
    let lr = lean4lean();
    let mut on = Vec::new();
    if checker_on("lean4lean") {
        on.push(format!("lean4lean {} `{}`", lr.r#ref, short(&lr.rev)));
    }
    if checker_on("leanchecker") {
        on.push(format!("leanchecker of {}", leanchecker_toolchain()));
    }
    let off: Vec<&str> = further_names()
        .into_iter()
        .filter(|n| !checker_on(n))
        .collect();
    if !on.is_empty() {
        s.push_str(&format!(
            "{}{};\n",
            on.join(", "),
            if slow_once() {
                " (first round only, and not under hyperfine, on all of Mathlib)"
            } else {
                ""
            }
        ));
    }
    if !off.is_empty() {
        s.push_str(&format!(
            "not run (`extra_checkers`): {};\n",
            off.join(", ")
        ));
    }
    let flags = env("FLAGS");
    let counter = env("COUNTER");
    s.push_str(&format!(
        "rustc flags `{}` (nano-lean: its own script's), {}; instructions by `{counter}`.\n\n",
        if flags.is_empty() { "(none)" } else { &flags },
        if branch.is_empty() {
            "nitrolean, gruszka and nano-lean PGO"
        } else {
            "gruszka and nano-lean PGO, nitrolean as built for its branch"
        }
    ));
    let notes = env("COUNTER_NOTES");
    let notes_text = if notes.is_empty() {
        String::new()
    } else {
        fs::read_to_string(&notes).unwrap_or_default()
    };
    if !notes_text.is_empty() {
        s.push_str("> **Note: instructions not counted.** Wall time, CPU time and peak RSS are measured as usual; the instructions column shows `-` where there is no count.\n>\n");
        for l in notes_text.lines() {
            s.push_str(&format!("> {l}\n"));
        }
        s.push('\n');
    } else if counter == "none" {
        s.push_str("> **Note: instructions not counted** (counter `none`). Wall time, CPU time and peak RSS are measured as usual.\n\n");
    }
    let (md, bad) = crate::bench::report(&fs::read_to_string(&out)?);
    s.push_str(&md);
    for b in &bad {
        eprintln!("{b}");
        ok = false;
    }
    s.push('\n');
    let mut hf: Vec<PathBuf> = fs::read_dir(&t)?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            let n = p
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            n.starts_with("hyperfine-") && n.ends_with(".json")
        })
        .collect();
    hf.sort();
    if !hf.is_empty() {
        s.push_str("### hyperfine (wall time only)\n\nRelative: the median over the smallest median of its group.\n\n");
        s.push_str("| command | runs | mean s | ± σ | median s | min s | max s | relative |\n");
        s.push_str("|---|--:|--:|--:|--:|--:|--:|--:|\n");
        for f in &hf {
            s.push_str(&hyperfine_rows(&fs::read_to_string(f)?)?);
        }
        s.push('\n');
    }
    if let Ok(p) = fs::read_to_string(t.join("profile.txt")) {
        s.push_str("### Profile\n\n");
        s.push_str(&p);
        s.push('\n');
    }
    s.push_str(&fs::read_to_string(t.join("probe.md")).unwrap_or_default());
    fs::write(t.join("summary.md"), &s)?;
    gh_append("GITHUB_STEP_SUMMARY", &s)?;
    if ok {
        Ok(())
    } else {
        Err(crate::util::exit_with(1, ""))
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn ls_remote() {
        let c = "ab".repeat(20);
        let out = format!("{c}\trefs/heads/bins\n{c}\trefs/heads/bins-old\n");
        assert_eq!(super::ls_remote_commit(&out, "bins"), Some(c));
        assert_eq!(super::ls_remote_commit(&out, "bin"), None);
        assert_eq!(super::ls_remote_commit("", "bins"), None);
        assert_eq!(
            super::ls_remote_commit("xyz\trefs/heads/bins\n", "bins"),
            None
        );
    }

    #[test]
    fn checkers_picked() {
        let names = ["a", "b"];
        let p = |s: &str, full: bool| super::pick_checkers(s, full, &names).unwrap();
        assert_eq!(p("", true), Vec::<&str>::new());
        assert_eq!(p("", false), vec!["a", "b"]);
        assert_eq!(p("all", true), vec!["a", "b"]);
        assert_eq!(p("none", false), Vec::<&str>::new());
        assert_eq!(p(" b, a b", true), vec!["b", "a"]);
        assert!(super::pick_checkers("c", true, &names).is_err());
    }

    #[test]
    fn toolchain_names() {
        assert!(super::toolchain_ok("leanprover/lean4:v4.36.0"));
        assert!(super::toolchain_ok("leanprover/lean4:nightly-2026-11-14"));
        assert!(!super::toolchain_ok("-x"));
        assert!(!super::toolchain_ok("a b"));
        assert!(!super::toolchain_ok("a;b"));
        assert!(!super::toolchain_ok(""));
    }

    #[test]
    fn ls_remote_ref() {
        let (a, c, d) = ("ab".repeat(20), "cd".repeat(20), "ef".repeat(20));
        let out = format!("{a}\trefs/heads/arena\n{c}\trefs/tags/t\n{d}\trefs/tags/t^{{}}\n");
        assert_eq!(super::ls_remote_ref_commit(&out, "arena"), Some(a));
        assert_eq!(super::ls_remote_ref_commit(&out, "t"), Some(d));
        assert_eq!(super::ls_remote_ref_commit(&out, "x"), None);
        assert!(super::is_commit(&"0a".repeat(20)));
        assert!(!super::is_commit("0a0a"));
    }

    #[test]
    fn ls_remote_tag() {
        let (a, c) = ("ab".repeat(20), "cd".repeat(20));
        let annotated = format!("{a}\trefs/tags/v0.2.7\n{c}\trefs/tags/v0.2.7^{{}}\n");
        assert_eq!(super::ls_remote_tag_commit(&annotated, "v0.2.7"), Some(c));
        let light = format!("{a}\trefs/tags/v0.2.7\n");
        assert_eq!(super::ls_remote_tag_commit(&light, "v0.2.7"), Some(a));
        assert_eq!(super::ls_remote_tag_commit(&light, "v0.2"), None);
        assert_eq!(super::ls_remote_tag_commit("", "v0.2.7"), None);
    }

    #[test]
    fn hyperfine_table() {
        let j = r#"{"results":[{"command":"a","mean":1.23456,"stddev":0.01,"median":1.2,"min":1.0,"max":2.0,"times":[1,2,3]},
                              {"command":"b","mean":2.5,"stddev":0.0,"median":2.4,"min":2.4,"max":2.6,"times":[1,2,3]}]}"#;
        let r = super::hyperfine_rows(j).unwrap();
        assert_eq!(
            r,
            "| a | 3 | 1.235 | 0.01 | 1.2 | 1 | 2 | 1 |\n| b | 3 | 2.5 | 0 | 2.4 | 2.4 | 2.6 | 2 |\n"
        );
    }
}
