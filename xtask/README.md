# xtask

The repository's tooling, in Rust: `cargo xtask <command>` (an alias in
`.cargo/config.toml` for `cargo run --package xtask --profile xtask --quiet --`).
It is a member of the Cargo workspace but not part of the published
`nitrolean` crate. `cargo xtask --help` and `cargo xtask <command> --help`
list every option.

| command | what |
|---|---|
| `public-check [RANGE \| --tree-only]` | nothing private in the tree or in the messages of the commits in RANGE (default `origin/main..HEAD`); binary and large files must be listed in `public-check.allow`; no scripts (`.sh`, `.bash`, `.zsh`, `.py`, `.pl`, `.rb` and the like, or a `#!` first line outside Rust and Lean sources) and no workflow or action `run:` block of more than three lines |
| `public-check-test` | `public-check` on planted violations, in a temporary repository |
| `selfcheck` | the corpus tables agree with each other and with `corpus/divergences.md`, and the corpus runner classifies results correctly (on a fake checker) |
| `fetch-corpus` | fetch the correctness corpus at pinned commits and export it into `corpus/exports` |
| `corpus` | run `target/release/nitrolean check` on every export of the corpus and compare the verdicts |
| `corpus-checksums` | print or check the SHA-256 of every export of the corpus |
| `lean-verdicts` | rerun Lean's `leanchecker` on the corpus and rewrite `corpus/expected-*.tsv` |
| `olean-equivalence MODULE` | the `.olean` reader gives the same environment as Lean's export |
| `install-elan` | install elan from its pinned release archive (CI) |
| `kernel-cases` | generate the kernel test cases of `tests/kernel` |
| `kc ...` | the kernel-computation benchmarks (`bench/kernel-compute`): `fetch-zenodo`, `fetch-lrat`, `fetch-mathlib-decide`, `build-checkers`, `measure`, `summarize`, `run-limited`, `lrat-trim`, `select-decide` |
| `matcert ...` | the matrix certificates (`bench/certificates`): `gen`, `exports`, `measure`, `table` |
| `mathlib ...` | the benchmark on all of Mathlib: `fetch` (its v4.36.0 export, checked by SHA-256), `run` (a checker's wall time, CPU time and peak memory at several thread counts), `rep25s-build CHECKOUT OUT` (the rep25s slice, `bench/mathlib/rep25s`, checked by line count, size and SHA-256) |
| `famous-sat ...` | cubes of famous cube-and-conquer SAT proofs (`bench/famous-sat`): `fetch`, `parallel`, `coverage`, `scaling`, `survey`, `cube-cnf`, `lrat-core`, `renumber` |
| `arena ...` | the Lean Kernel Arena benchmark (`bench/arena`): `fetch`, `run`, `report`, `pin`, `collect`, `verify` |
| `oracle ...` | the per-declaration oracle against Lean's checker (`bench/oracle`): `build`, `run`, `reduce`, `all` |
| `pgo EXPORT... [--repo] [--rustflags FLAGS] [--bolt]`, `pgo --use PROFDATA` | a profile-guided `target/release/nitrolean`: an instrumented build checks each export on one thread, `llvm-profdata` (`rustup component add llvm-tools`) merges the profiles into `target/pgo/nitrolean.profdata`, and the release build uses it; `--repo` trains on the exports in the repository (`tests/kernel` and the `Init` prefix in `bench/arena/pgo`); `--use` builds with a profile made before; `--bolt` then lays out the binary's code with LLVM's BOLT on a profile of the same exports (`--bolt-profile perf|instrument`, `--bolt-dir DIR` for `llvm-bolt` and `merge-fdata`), and fails unless the result's output matches the binary before BOLT on every training export at `-j 1` and `-j 4` |
| `perf-lines --raw DIR --name NAME [--bin BIN] [--period N] [--dir DIR] -- CMD...` | the Mathlib benchmark's profile by source line (`bench profile`): tries `mem_load_retired.l2_miss` and `br_misp_retired.all_branches` alone at `:upp`, `:up`, then `:u` (marked approximate), records CMD with those perf takes (each alone if not together), and writes the reports, the binary, perf's errors (`record-notes.txt`) and a Markdown table (`lines-NAME.md`) into DIR |
| `perf-lines-test` | `perf-lines` on a fake `perf`: precise, fallback to `:u`, one event refused, events refused together |
| `bench ...` | the benchmarks' measuring tools: `ab-probe META` (prepare a runner for `ab-run`, describe it), `ab-run OUT.tsv` (A/B/B/A or B/A/A/B quadruples of two builds under GNU time and `perf stat`, one row per run), `probe CHOICE` (how instructions can be counted here: perf, perf-u, cachegrind or none), `measure NAME OUT.tsv CMD` (one run measured as the Lean Kernel Arena measures it), `report RESULTS.tsv` (medians and ratios of `measure`'s rows), `profile OUT.md RAW_DIR` (perf stat and perf record of nitrolean and gruszka) |
| `ab-summary BUILD.json OUT.md OUT.json ROWS...` | the A/B benchmark's summary, from every machine's rows |
| `ab-ci ...`, `mathlib-ci ...`, `ci ...` | the steps of the workflows that do more than run one command (`.github/workflows`): each reads its inputs from the environment the step sets |

The repository holds only Rust and Lean: no shell or other scripts, and no
workflow `run:` step of more than three lines (`public-check` refuses them);
tooling goes here. The commands drive git, curl, elan, lake and the checkers directly. Lean
sources stay Lean; the upstream tools some benchmarks use (the Arena's
`lka.py`, LRAT-Catcher's `gen_php.py`) are run as they are.
