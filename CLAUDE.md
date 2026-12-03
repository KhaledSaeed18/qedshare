# CLAUDE.md

Guidance for Claude Code when working in this repository.

## Project in one paragraph

A formally verified Shamir's Secret Sharing CLI in **Lean 4**. Arithmetic is byte-wise over
**GF(2⁸)** (AES polynomial `x⁸ + x⁴ + x³ + x + 1`, `0x11B`). Splitting = random polynomial with
the secret at `x = 0`, evaluated with Horner's method. Reconstruction = Lagrange interpolation at
`x = 0`. The point of the project is that the key properties are **theorems checked by Lean**, not
just tests. The current phase is tracked in `docs/05-roadmap.md` — read `docs/` before writing code.

## Read first

**`docs/` is local-only.** It is in `.gitignore` and not on GitHub (it was public until
2026-12-03, so older commits still contain it). Keep it up to date locally as before, but never
`git add` it, and never link to it from anything public (README, code comments, CI, articles).
Public readers get the essentials from the README sections "Guarantees", "What you have to trust",
"Threat model", "Share format", "Design" and "Building"; keep those in sync with `docs/`.

1. `docs/05-roadmap.md` — what phase we are in and what is next.
2. `docs/02-architecture.md` — module layout and the pure-core / IO-shell rule.
3. `docs/03-theorems.md` — the theorem list; keep it in sync with the code.
4. `docs/04-threat-model.md` — what we do and do not claim.
5. `docs/07-development.md` — toolchain install, build, CI, proof workflow and release steps.
6. `docs/decisions/` — accepted ADRs (name, Mathlib, GF256 representation, …). Don't re-decide them.

## Commands

```sh
lake build                     # build library + CLI (must pass with zero errors)
lake test                      # run test vectors (once Tests/ exists)
lake exe qedshare --help       # run the CLI
cd proofs && lake exe cache get && lake build   # Mathlib-based proofs (separate package)
```

The Lean version is pinned in `lean-toolchain`, and the root and `proofs/` packages use the same
version. Only pin a version that has a matching Mathlib tag. Do not bump it casually; a bump is its
own commit and updates both files.

## Architecture rules

- **Pure core, thin IO shell.** Everything under `QedShare/` is pure (no `IO`) except
  randomness, which is passed in as an argument (bytes), never fetched inside the core.
  Only `QedShareCli/` touches files, stdin/stdout, and the OS RNG.
- **Layering is one-way:** `Field → Poly → Shamir → Encoding → QedShareCli`. Lower layers never import
  higher ones. The separate `proofs/` package sits on top and may import any layer.
- **Spec vs implementation.** Each fast/constant-time function has a simple, obviously-correct
  `spec` version next to it, and a theorem that they agree. Proofs are written about the spec
  where possible and transferred through that equivalence.
- **No secret-dependent branches or table lookups** in GF(2⁸) multiply/inverse used on secret data.

## Proof rules

- `sorry` is allowed only on feature branches. `main` must contain **zero** `sorry`.
- Every theorem listed in `docs/03-theorems.md` must exist in code with the same name, and its
  status column must be updated in the same commit that proves it.
- `bv_decide` and `decide` are the preferred tools for GF(2⁸) facts (finite, 256 elements).
- `bv_decide` adds one auxiliary axiom per call (`<thm>._native.bv_decide.ax_…`: "the compiled
  LRAT checker accepted the certificate"). That is acceptable, but every headline theorem must be
  listed in `proofs/QedShareProofs/Axioms.lean` with an `#audit_axioms` line, which prints its
  axioms and fails the build on anything outside the trusted base (`docs/03-theorems.md`).
- Avoid `native_decide` unless discussed — prefer `decide` or `bv_decide`.
- **Mathlib lives only in `proofs/`** (ADR 0004). The root package (`QedShare/`, `QedShareCli/`, `Tests/`)
  must never `require` or `import` Mathlib. Write a proof in the root package when you can do it
  without Mathlib; use `proofs/` only when Mathlib is really needed. `proofs/` states theorems about
  root-package definitions and never redefines them.

## Code style

- Lean 4 naming: `lowerCamelCase` for defs/theorems, `UpperCamelCase` for types and namespaces.
- One concept per file; files stay small.
- Doc-comment (`/-- ... -/`) every public def and theorem, stating the property in plain English.
- Prefer total functions and `Option`/`Except` over panics. No `partial def` in the core.

## Testing

- Known-answer tests for GF(2⁸) multiply/inverse (from AES references).
- Round-trip tests: `combine (split s) = s` over many random secrets and parameter choices.
- Negative tests: duplicate shares, mixed share sets, `k > n`, `x = 0`, corrupted checksum.

## Git

- Conventional commits (`feat:`, `fix:`, `proof:`, `docs:`, `chore:`, `test:`).
- Small commits; proofs and the docs status update go together.

## Do not

- Do not implement RSA/AES/other primitives here — out of scope. One exception (ADR 0009):
  GF(2¹²⁸) as a tower of quadratic extensions over our GF(2⁸), for the AMD tag and the share
  tokens of ADR 0010 (`+` and `×` only in the core, built from the constant-time GF(2⁸) multiply).
- Do not claim guarantees in README that are not proven; README status must match `docs/03-theorems.md`.
- Do not read secrets into logs or error messages.
