# Development setup and Phase 0 plan

This is everything needed to go from "docs only" to "a building Lean project with CI". It is
written so that a fresh session can follow it without any other context.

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

## 2. Phase 0 scaffolding (target state)

The repo already has the folders `QedShare/`, `Cli/`, `Tests/`, `proofs/QedShareProofs/` (with
`.gitkeep` files). Phase 0 adds the files below. Write them by hand rather than running
`lake init` in this folder: Lake's template would name the module `Qedshare`, not `QedShare`, and
add files we don't want. To see what current Lake generates, run `lake new tmpcheck` once in the
scratch directory and copy the conventions from there.

### `lean-toolchain`
```
leanprover/lean4:v4.36.0
```
Before pinning, check that this is still the latest **stable** release (not `-rc`) **and** that
Mathlib has a matching tag (`git ls-remote --tags https://github.com/leanprover-community/mathlib4 v4.36.0`).
See ADR 0004 for why that matters.

### `lakefile.toml` (sketch: check the field names against the current Lake docs)
```toml
name = "qedshare"
version = "0.1.0"
defaultTargets = ["QedShare", "qedshare"]

[[lean_lib]]
name = "QedShare"            # pure core: Field, Poly, Shamir, Encoding

[[lean_exe]]
name = "qedshare"            # the CLI binary
root = "Cli.Main"
```
The real `lakefile.toml` also declares `[[lean_lib]] name = "Cli"`, so that Lake can find the
`Cli.*` modules that `Cli.Main` imports.
**No `[[require]]` for Mathlib here**, ever (ADR 0004). The `proofs/` package gets its own
`lakefile.toml` and `lean-toolchain` later, in the Phase 2 spike.

### `QedShare.lean` (library root)
A doc comment describing the library, plus `import QedShare.Field.Basic` (or similar) once real
modules exist. In Phase 0, one tiny placeholder module is enough to prove that the library builds,
e.g. `QedShare/Version.lean` with `def QedShare.version : String := "0.1.0-dev"`.

### `Cli/Main.lean` (minimal CLI)
- `qedshare --help` prints usage (`split`, `combine`, planned flags) and a line saying it is not
  implemented yet.
- `qedshare --version` prints `QedShare.version`.
- Anything else prints usage to stderr and exits with code 1.
- No `partial def`, and no reading of secrets yet.

### `.github/workflows/ci.yml`
- Triggers: `push` and `pull_request` on `main`.
- One job on `ubuntu-latest`: `actions/checkout` (current major version), then
  `leanprover/lean-action@v1` (latest v1.x; check its README for input names).
- Build with `lake build --wfail` (lean-action input `build-args: "--wfail"`). `--wfail` turns
  every warning into an error. `declaration uses 'sorry'` is a warning, so any `sorry` fails CI.
  (The original plan grepped the build log; `--wfail` does the same job and is stricter.)
- Smoke-test the CLI with `lake exe qedshare --help` / `--version`.
- Add a CI status badge to the top of `README.md`.
- Later phases add: `lake test` (Phase 1), and a second job for `proofs/` with Mathlib's cache and
  the axiom audit (Phase 5). Both exist now: see `.github/workflows/ci.yml` (jobs `build` and
  `proofs`).

## 3. Phase 0 acceptance check

```sh
lake build --wfail            # zero errors, zero warnings (CI runs exactly this)
lake exe qedshare --help      # prints usage
lake exe qedshare --version   # prints 0.1.0-dev
```
Then push and confirm the GitHub Actions run is green.

## 4. Suggested commits

1. `chore: pin Lean toolchain v4.36.0`
2. `feat: scaffold Lake package, library root and CLI stub`
3. `ci: build with lean-action and fail on sorry`
4. `docs: mark Phase 0 done in roadmap and README`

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
