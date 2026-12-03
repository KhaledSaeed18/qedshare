# Roadmap

Each phase ends with `lake build` green, zero `sorry`, and the docs updated.

## Phase 0 — Setup
Step-by-step instructions: [`07-development.md`](07-development.md).

- [x] Choose final project name → `qedshare` (ADR 0003)
- [x] Choose license → Apache-2.0 (`LICENSE`)
- [x] Decide on Mathlib → only in a separate `proofs/` package (ADR 0004)
- [x] Decide GF(2⁸) representation → `GF256` wrapping `UInt8` (ADR 0005)
- [x] `.gitignore` ready for a public repo; commits use the GitHub noreply email
- [x] GitHub repo created: https://github.com/KhaledSaeed18/qedshare (public)
- [x] First push of `main` (planning docs)
- [x] Rename local folder `~/lean-shamir/` → `~/qedshare/`
- [x] Install `elan` (`07-development.md` §1)
- [x] Pin `lean-toolchain` to latest stable **that has a Mathlib tag** → `v4.36.0`
- [x] `lakefile.toml`: library `QedShare` + library `Cli` + executable `qedshare`, no Mathlib (§2)
- [x] `QedShare.lean` + `QedShare/Version.lean`; `Cli/Main.lean` with `--help` / `--version` (§2)
- [x] `lake build --wfail` green; `lake exe qedshare --help` works (§3)
- [x] CI: `.github/workflows/ci.yml` with `leanprover/lean-action`, `lake build`
- [x] CI: fail on `sorry`, via `lake build --wfail` (every warning, including `sorry`, is an error)
- [x] CI badge in README; first green run on GitHub

## Phase 1 — Field GF(2⁸)
- [x] ADR: representation → `structure GF256 where val : UInt8` (ADR 0005)
- [x] `mulSpec` (textbook, readable) and `mul` (constant-time `xtime` + masks)
- [x] `inv` via `a²⁵⁴`
- [x] Spike: time `bv_decide` on `mul_assoc` → timed out; proved via bit decomposition instead
- [x] Prove `mul_eq_mulSpec`, field laws, `mul_inv`
- [x] Known-answer tests from AES references (FIPS 197); set up `lake test` (also in CI)

## Phase 2 — Polynomials
- [x] Horner `eval`; prove `eval_zero`, `horner_eq_sum`, `eval_add`, `eval_mul`, `eval_smul`
- [x] Vanishing polynomial `g`; prove `eval_vanishing`
- [x] Lagrange `interpolateAtZero` (executable)
- [x] Round-trip tests (no proof yet)
- [x] Spike: create the `proofs/` package, add a `Field GF256` instance, and state
      `interpolate_correct` against Mathlib `Lagrange` (it may stay `sorry` on a branch). This
      lowers the biggest risk early.

## Phase 3 — Shamir core + Encoding
- [x] `Params` + `Params.mk?`; prove `Params.mk?_isSome_iff`
- [x] `split` (randomness as argument), `combine k shares`
- [x] Prove `split_length`, `split_no_zero_index`, `split_distinct_indices`
- [x] Prove `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index`
- [x] Prove `perfect_secrecy` (core, no Mathlib)
- [x] Share text format (see `06-share-format.md`): CRC-32 per share, CRC-32 secret tag (`withTag`/`stripTag`), set id field
- [x] Prove `decode_encode`

## Phase 4 — CLI (first usable release)
- [x] `split --threshold k --shares n [--in f] [--out-dir d]`, `combine [files…]` (stdin when no files)
- [x] Secret is read from stdin or a file only, never from argv
- [x] OS randomness (`IO.getRandomBytes`): `/dev/urandom` on macOS and Linux, recorded in
      `04-threat-model.md`
- [x] Clear error messages that never include secret bytes
- [x] Negative tests (unit tests + end-to-end round trip in CI)
- [x] ~~Tag `v0.1.0`~~ skipped: the Phase 5 proofs landed first, so the first release is `v0.2.0`

## Phase 5 — Headline proofs (`proofs/` package)
- [x] `interpolate_correct` → `combine_split`
- [x] `perfect_secrecy_card` (plus `validRand_finite`)
- [x] `proofs/QedShareProofs/Axioms.lean` audit (`#audit_axioms`, fails the build outside the trusted base)
- [x] CI: second job that builds `proofs/` (`lake exe cache get && lake build`) and runs the axiom audit
- [x] Tag `v0.2.0` (first release)

## Phase 6 — Polish & publish
- [x] README "what is proven" table matches reality
- [x] doc-gen4 API docs on GitHub Pages → https://khaledsaeed18.github.io/qedshare/ (root package;
      `proofs/` is not included, see `07-development.md` §5)
- [ ] Reservoir listing. Checked 2026-12-03 against
      https://reservoir.lean-lang.org/inclusion-criteria: public non-fork GitHub repo ✓, root
      `lake-manifest.json` ✓, OSI-approved license recognized by GitHub (Apache-2.0) ✓,
      at least 2 stars ✓ (3). No submission step: Reservoir indexes eligible repos about daily;
      tick this once https://reservoir.lean-lang.org/@KhaledSaeed18/qedshare exists.
      Lakefile metadata (`description`, `keywords`, `license`, `homepage`) is set; releases are
      picked up from `v*` tags (Lake's default `versionTags`).
- [ ] Blog post / write-up (also usable for CENG625)

## Later (v2 ideas)
- Feldman verifiable secret sharing
- Mnemonic word encoding for shares
- Compatibility mode with an existing tool's format
