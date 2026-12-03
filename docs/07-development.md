# Development

How to install the toolchain, build, test, work on proofs, and release. It is written so that a
fresh session can follow it without any other context.

## 1. Install the toolchain

Lean is installed through **elan**, Lean's version manager (it works like `rustup` or `nvm`). elan
reads the `lean-toolchain` file in each project and downloads that exact Lean version on first use.
**Lake**, Lean's build tool and package manager (like `cargo` or `npm`), comes with every Lean
version.

macOS (Apple Silicon) and Fedora Linux use the same command:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
source "$HOME/.elan/env"        # or open a new terminal
elan --version
```

`--default-toolchain none` is intentional: the project's `lean-toolchain` file picks the version,
and there is no global default.

Editor: VS Code with the official **Lean 4** extension (`leanprover.lean4`). It shows proof goals
live as you move the cursor through a proof. That is the main way to work on proofs.

## 2. How the project is built

Phase 0 (scaffolding) is done; its step-by-step plan is in the git history. The current setup:

- **Two Lake packages, one Lean version.** The root package (`lakefile.toml`) has the libraries
  `QedShare` (pure core), `QedShareCli` (IO shell; ADR 0006 explains the name) and `Tests`, and
  the executables `qedshare` (CLI, root `QedShareCli.Main`) and `tests` (the `lake test` driver). It never requires Mathlib (ADR 0004). `proofs/` is a
  separate package that requires the root package by path and Mathlib by tag. Both
  `lean-toolchain` files pin the same version (`v4.36.0`). A version bump is its own commit, and it
  updates both files and the Mathlib tag in `proofs/lakefile.toml`. Only pick a version that has a
  matching Mathlib tag:
  `git ls-remote --tags https://github.com/leanprover-community/mathlib4 <version>`.
- **Version string:** `QedShare/Version.lean`, plus `version` in both `lakefile.toml` files. Bump
  all three together before tagging a release.
- **`--wfail` everywhere.** `lake build --wfail` turns every warning into an error, and
  `declaration uses 'sorry'` is a warning, so a `sorry` cannot pass CI.

## 3. CI (`.github/workflows/ci.yml`)

Runs on every push and pull request to `main`, using `leanprover/lean-action@v1`:

- **`build`:** `lake build --wfail`, `lake test`, a warning-free build of the tests, a CLI smoke
  test (`--help`, `--version`), and an end-to-end split/combine round trip. The round trip also
  checks that too few shares and a damaged share are rejected.
- **`proofs`:** builds `proofs/` with Mathlib's prebuilt cache and `--wfail`. This includes
  `QedShareProofs.Axioms`, which fails the build if a headline theorem depends on `sorry` or any
  axiom outside the trusted base.

## 4. Releasing

1. Bump the version (see above), commit, push, and wait for both CI jobs to pass.
2. `git tag -a vX.Y.Z <commit> -m "..."` and `git push origin vX.Y.Z`.
3. `gh release create vX.Y.Z --verify-tag --notes-file <notes>`. The notes should list what is
   proven and what is not, matching `docs/03-theorems.md`.

## Daily commands

```sh
lake build                     # build library + CLI
lake test                      # run tests (from Phase 1)
lake exe qedshare --help       # run the CLI
lake clean                     # wipe build output (.lake/)
cd proofs && lake exe cache get && lake build --wfail   # Mathlib proofs + axiom audit
```

The first `lake exe cache get` downloads several GB of prebuilt Mathlib files; later runs reuse
them from `proofs/.lake/`. `proofs/` must use the same `lean-toolchain` as the root package, and
its `lakefile.toml` pins Mathlib to the tag with the same name (`v4.36.0`). Working on a proof in
VS Code: open the `proofs/` folder itself (not the repo root), so the editor uses that package's
Mathlib.

```sh
# Axiom audit only (prints every headline theorem's axioms):
cd proofs && lake env lean QedShareProofs/Axioms.lean
```
