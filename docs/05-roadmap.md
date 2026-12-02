# Roadmap

Each phase ends with `lake build` green and docs updated.

## Phase 0 — Setup
- [x] Choose final project name → `qedshare` (ADR 0003)
- [ ] Rename local folder `lean-shamir/` → `qedshare/`
- [x] Choose license → Apache-2.0 (`LICENSE`)
- [ ] Install `elan`; `lake init` with library `QedShare` + executable `qedshare`
- [ ] Pin `lean-toolchain` to latest stable
- [ ] `.gitignore`, GitHub repo, first commit
- [ ] CI: GitHub Actions running `lake build` (and later `lake test`)

## Phase 1 — Field GF(2⁸)
- [ ] ADR: `UInt8` vs `BitVec 8`
- [ ] `mulSpec` (textbook, readable) and `mul` (constant-time `xtime` + masks)
- [ ] `inv` via `a²⁵⁴`
- [ ] Prove `mul_eq_mulSpec`, field laws, `mul_inv`
- [ ] Known-answer tests from AES references

## Phase 2 — Polynomials
- [ ] Horner `eval`, prove `eval_zero`, `horner_eq_sum`
- [ ] Lagrange `interpolateAtZero` (executable)
- [ ] Round-trip tests (no proof yet)

## Phase 3 — Shamir core + Encoding
- [ ] `Params` with validated bounds
- [ ] `split` (randomness as argument), `combine`
- [ ] Share text format (see `06-share-format.md`), checksum, set id
- [ ] Prove `split_no_zero_index`, `split_distinct_indices`, `decode_encode`

## Phase 4 — CLI (first usable release)
- [ ] `split --threshold k --shares n`, `combine <files…>`
- [ ] OS randomness (`IO.getRandomBytes`), stdin/stdout, clear errors
- [ ] Negative tests
- [ ] Tag `v0.1.0` (correctness proofs may still be partial — README must say so)

## Phase 5 — Headline proofs
- [ ] ADR: add Mathlib or not
- [ ] `interpolate_correct` → `combine_split`
- [ ] `perfect_secrecy`
- [ ] `Proofs/Axioms.lean` audit
- [ ] Tag `v0.2.0`

## Phase 6 — Polish & publish
- [ ] README "what is proven" table matches reality
- [ ] doc-gen4 API docs on GitHub Pages
- [ ] Reservoir listing
- [ ] Blog post / write-up (also usable for CENG625)

## Later (v2 ideas)
- Feldman verifiable secret sharing
- Mnemonic word encoding for shares
- Compatibility mode with an existing tool's format
