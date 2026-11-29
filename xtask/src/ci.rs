//! `cargo xtask install-elan`: installs elan from its release archive,
//! checked against a pinned SHA-256, for the CI workflows.

use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::util::{run, sha256_file};

#[derive(clap::Args)]
pub struct InstallElanArgs {
    /// The elan release (e.g. v4.4.0)
    #[arg(long, env = "ELAN_VERSION")]
    version: String,
    /// The SHA-256 of its x86_64 Linux archive
    #[arg(long, env = "ELAN_SHA256")]
    sha256: String,
    /// The SHA-256 of its aarch64 Linux archive (needed on aarch64)
    #[arg(long, env = "ELAN_SHA256_AARCH64")]
    sha256_aarch64: Option<String>,
    /// Also install this toolchain
    #[arg(long)]
    toolchain: Option<String>,
}

pub fn install_elan(a: InstallElanArgs) -> Result<()> {
    let home = PathBuf::from(std::env::var_os("HOME").unwrap_or_default());
    let bin = home.join(".elan/bin");
    if !crate::util::is_executable(&bin.join("elan")) {
        let tmp = std::env::temp_dir().join(format!("elan-{}", std::process::id()));
        std::fs::create_dir_all(&tmp)?;
        let archive = tmp.join("elan.tar.gz");
        let arch = std::env::consts::ARCH;
        let want = match arch {
            "x86_64" => a.sha256.clone(),
            "aarch64" => a.sha256_aarch64.clone().context(
                "install-elan: on aarch64, give --sha256-aarch64 or ELAN_SHA256_AARCH64",
            )?,
            _ => bail!("install-elan: no pinned elan archive for {arch}"),
        };
        let url = format!(
            "https://github.com/leanprover/elan/releases/download/{}/elan-{arch}-unknown-linux-gnu.tar.gz",
            a.version
        );
        run(Command::new("curl")
            .args(["-sSfL", "-o"])
            .arg(&archive)
            .arg(&url))?;
        let got = sha256_file(&archive)?;
        if got != want {
            bail!("install-elan: {url}: SHA-256 {got}, expected {want}");
        }
        run(Command::new("tar")
            .arg("-xzf")
            .arg(&archive)
            .arg("-C")
            .arg(&tmp))?;
        run(Command::new(tmp.join("elan-init")).args([
            "-y",
            "--no-modify-path",
            "--default-toolchain",
            "none",
        ]))?;
        let _ = std::fs::remove_dir_all(&tmp);
    }
    if let Some(p) = std::env::var_os("GITHUB_PATH") {
        use std::io::Write;
        let mut f = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(p)?;
        writeln!(f, "{}", bin.display())?;
    }
    if let Some(tc) = a.toolchain {
        run(Command::new(bin.join("elan")).args(["toolchain", "install", &tc]))?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// `cargo xtask ci ...`: the steps of the CI workflows that do more than run
// one command.

/// Parses a command's arguments, as clap would from its command line.
pub fn parse_args<T: clap::Args>(argv: &[String]) -> Result<T> {
    #[derive(clap::Parser)]
    struct Wrap<A: clap::Args> {
        #[command(flatten)]
        a: A,
    }
    let it = std::iter::once("xtask".to_string()).chain(argv.iter().cloned());
    let w = <Wrap<T> as clap::Parser>::try_parse_from(it)?;
    Ok(w.a)
}

/// An environment variable, or "" if unset.
pub fn env(k: &str) -> String {
    std::env::var(k).unwrap_or_default()
}

/// Appends a line to the file named by the environment variable `var`
/// (GITHUB_ENV, GITHUB_OUTPUT, GITHUB_STEP_SUMMARY, GITHUB_PATH); nothing
/// if it is unset.
pub fn gh_append(var: &str, text: &str) -> Result<()> {
    use std::io::Write;
    if let Some(p) = std::env::var_os(var) {
        let mut f = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(&p)
            .with_context(|| format!("{var}: cannot open"))?;
        f.write_all(text.as_bytes())?;
        if !text.ends_with('\n') {
            f.write_all(b"\n")?;
        }
    }
    Ok(())
}

/// Prints `::error::MSG` (an annotation in GitHub's log) and fails.
pub fn gh_error(msg: &str) -> anyhow::Error {
    println!("::error::{msg}");
    crate::util::exit_with(1, "")
}

/// `df -h PATHS | tail -n +2` (or only the last line with `last`).
pub fn df(paths: &[&str], last: bool) {
    let out = crate::bench::stdout_of(Command::new("df").arg("-h").args(paths));
    let lines: Vec<&str> = out.lines().skip(1).collect();
    let shown = if last {
        &lines[lines.len().saturating_sub(1)..]
    } else {
        &lines[..]
    };
    for l in shown {
        println!("{l}");
    }
}

/// `free -g`.
pub fn free() {
    let _ = Command::new("free").arg("-g").status();
}

#[derive(clap::Subcommand)]
pub enum Cmd {
    /// Remove the runner's unused toolchains and add 8 GB of swap.
    FreeDisk {
        /// Also prune Docker's images.
        #[arg(long)]
        docker: bool,
    },
    /// Install LLVM 21's BOLT from apt.llvm.org.
    InstallBolt,
    /// public-check on what the push or pull request adds (EVENT, PR_BASE,
    /// PR_HEAD, BEFORE, AFTER from the environment).
    PublicCheck,
    /// The .olean reader's tests on the toolchain's own files.
    OleanReaderTests {
        #[arg(long, env = "LEAN_TOOLCHAIN")]
        toolchain: String,
    },
    /// Check Init and Std from their .olean files, with theorem values read
    /// when checked and at load time.
    OleanCheck {
        #[arg(long, env = "LEAN_TOOLCHAIN")]
        toolchain: String,
    },
}

pub fn main(cmd: Cmd) -> Result<()> {
    match cmd {
        Cmd::FreeDisk { docker } => free_disk(docker),
        Cmd::InstallBolt => install_bolt(),
        Cmd::PublicCheck => public_check_event(),
        Cmd::OleanReaderTests { toolchain } => {
            let prefix = crate::util::lean_prefix(&toolchain)?;
            run(Command::new("cargo")
                .args(["test", "--release", "--locked", "olean"])
                .env("NITROLEAN_LEAN_LIB", prefix.join("lib/lean"))
                .current_dir(crate::util::root()))
        }
        Cmd::OleanCheck { toolchain } => {
            let lib = crate::util::lean_prefix(&toolchain)?.join("lib/lean");
            let root = crate::util::root();
            run(Command::new("cargo")
                .args(["build", "--release", "--locked"])
                .current_dir(&root))?;
            for lazy in ["1", "0"] {
                for m in ["Init", "Std"] {
                    println!("{m}, NITROLEAN_LAZY_PROOFS={lazy}");
                    run(Command::new(root.join("target/release/nitrolean"))
                        .args(["check", "--olean", m, "--search-path"])
                        .arg(&lib)
                        .env("NITROLEAN_LAZY_PROOFS", lazy))?;
                }
            }
            Ok(())
        }
    }
}

fn sudo(args: &[&str]) -> Command {
    let mut c = Command::new("sudo");
    c.args(args);
    c
}

/// Exporting all of Mathlib takes about 14 GB of memory: the runner's
/// unused toolchains go and 8 GB of swap are added.
pub fn free_disk(docker: bool) -> Result<()> {
    if docker {
        df(&["/"], true);
    }
    run(&mut sudo(&[
        "rm",
        "-rf",
        "/usr/share/dotnet",
        "/usr/local/lib/android",
        "/opt/ghc",
        "/usr/local/.ghcup",
        "/opt/hostedtoolcache/CodeQL",
        "/usr/local/share/boost",
        "/usr/local/share/powershell",
    ]))?;
    if docker {
        let _ = sudo(&["docker", "image", "prune", "-af"])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status();
    }
    let _ = sudo(&["swapoff", "-a"]).status();
    run(&mut sudo(&["rm", "-f", "/mnt/swapfile", "/swapfile"]))?;
    run(&mut sudo(&["fallocate", "-l", "8G", "/swapfile"]))?;
    run(&mut sudo(&["chmod", "600", "/swapfile"]))?;
    run(sudo(&["mkswap", "/swapfile"]).stdout(std::process::Stdio::null()))?;
    run(&mut sudo(&["swapon", "/swapfile"]))?;
    df(&["/"], true);
    free();
    Ok(())
}

/// Runs `sudo tee PATH` with `data` on its standard input (output dropped).
fn sudo_write(path: &str, data: &[u8]) -> Result<()> {
    use std::io::Write;
    let mut c = sudo(&["tee", path]);
    c.stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null());
    let mut child = c.spawn().context("cannot run sudo tee")?;
    child.stdin.take().context("no stdin")?.write_all(data)?;
    crate::util::check_status(&c, child.wait()?)
}

/// LLVM 21's BOLT, from LLVM's own Ubuntu packages.
pub fn install_bolt() -> Result<()> {
    let os = std::fs::read_to_string("/etc/os-release").context("/etc/os-release")?;
    let codename = os
        .lines()
        .find_map(|l| l.strip_prefix("VERSION_CODENAME="))
        .map(|v| v.trim_matches('"').to_string())
        .context("no VERSION_CODENAME in /etc/os-release")?;
    let key = Command::new("curl")
        .args(["-sSfL", "https://apt.llvm.org/llvm-snapshot.gpg.key"])
        .output()
        .context("cannot run curl")?;
    anyhow::ensure!(key.status.success(), "curl failed ({})", key.status);
    sudo_write("/etc/apt/trusted.gpg.d/apt.llvm.org.asc", &key.stdout)?;
    sudo_write(
        "/etc/apt/sources.list.d/llvm-21.list",
        format!("deb http://apt.llvm.org/{codename}/ llvm-toolchain-{codename}-21 main\n")
            .as_bytes(),
    )?;
    run(&mut sudo(&["apt-get", "update", "-q"]))?;
    run(&mut sudo(&["apt-get", "install", "-y", "-q", "bolt-21"]))?;
    let v =
        crate::bench::stdout_of(Command::new("/usr/lib/llvm-21/bin/llvm-bolt").arg("--version"));
    for l in v.lines().take(3) {
        println!("{l}");
    }
    Ok(())
}

/// Nothing private in the tree or in the new commits' messages: on a pull
/// request its commits, on a push those it adds (all of it if the commit
/// before is unknown).
fn public_check_event() -> Result<()> {
    let before = env("BEFORE");
    let after = env("AFTER");
    let range = if env("EVENT") == "pull_request" {
        format!("{}..{}", env("PR_BASE"), env("PR_HEAD"))
    } else if before.chars().any(|c| c != '0')
        && Command::new("git")
            .args(["cat-file", "-e", &format!("{before}^{{commit}}")])
            .status()
            .map(|s| s.success())
            .unwrap_or(false)
    {
        format!("{before}..{after}")
    } else {
        after
    };
    crate::public_check::main(parse_args(&[range])?)
}
