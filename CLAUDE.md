# CLAUDE.md

Guidance for Claude Code when working in this repository.

## Project in one paragraph

A formally verified Shamir's Secret Sharing CLI in **Lean 4**. Arithmetic is byte-wise over
**GF(2⁸)** (AES polynomial `x⁸ + x⁴ + x³ + x + 1`, `0x11B`). Splitting = random polynomial with
the secret at `x = 0`, evaluated with Horner's method. Reconstruction = Lagrange interpolation at
`x = 0`. The point of the project is that the key properties are **theorems checked by Lean**, not
just tests. The project is currently in the **planning phase** — read `docs/` before writing code.

## Read first

1. `docs/05-roadmap.md` — what phase we are in and what is next.
2. `docs/02-architecture.md` — module layout and the pure-core / IO-shell rule.
3. `docs/03-theorems.md` — the theorem list; keep it in sync with the code.
4. `docs/04-threat-model.md` — what we do and do not claim.

## Commands

```sh
lake build                     # build library + CLI (must pass with zero errors)
lake test                      # run test vectors (once Tests/ exists)
lake exe lean-shamir --help    # run the CLI
```

The Lean version is pinned in `lean-toolchain`. Do not bump it casually; a bump is its own commit.

## Architecture rules

- **Pure core, thin IO shell.** Everything under `LeanShamir/` is pure (no `IO`) except
  randomness, which is passed in as an argument (bytes), never fetched inside the core.
  Only `Cli/` touches files, stdin/stdout, and the OS RNG.
- **Layering is one-way:** `Field → Poly → Shamir → Encoding → Cli`. Lower layers never import
  higher ones.
- **Spec vs implementation.** Each fast/constant-time function has a simple, obviously-correct
  `spec` version next to it, and a theorem that they agree. Proofs are written about the spec
  where possible and transferred through that equivalence.
- **No secret-dependent branches or table lookups** in GF(2⁸) multiply/inverse used on secret data.

## Proof rules

- `sorry` is allowed only on feature branches. `main` must contain **zero** `sorry`.
- Every theorem listed in `docs/03-theorems.md` must exist in code with the same name, and its
  status column must be updated in the same commit that proves it.
- `bv_decide` and `decide` are the preferred tools for GF(2⁸) facts (finite, 256 elements).
- `bv_decide` relies on the `Lean.ofReduceBool` axiom. That is acceptable, but every headline
  theorem must be listed in `Proofs/Axioms.lean` with a `#print axioms` check so the trusted base
  stays visible.
- Avoid `native_decide` unless discussed — prefer `decide` or `bv_decide`.
- Mathlib is **not** a dependency yet. Adding it is a decision (see `docs/decisions/`); do not add
  it as a side effect of another change.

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

- Do not implement RSA/AES/other primitives here — out of scope.
- Do not claim guarantees in README that are not proven; README status must match `docs/03-theorems.md`.
- Do not read secrets into logs or error messages.
