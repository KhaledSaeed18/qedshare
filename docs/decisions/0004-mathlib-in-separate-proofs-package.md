# ADR 0004 — Mathlib only in a separate `proofs/` package

- Status: Accepted
- Date: 2026-12-03

## Context
`interpolate_correct` (and so `combine_split`) rests on one fact: a polynomial of degree `< k` is
fully determined by its values at `k` distinct points. Lean core does not have this fact. Mathlib
proves it for every field (`Mathlib.LinearAlgebra.Lagrange`: `Lagrange.interpolate`,
`Polynomial.eq_interpolate`). Proving it again from scratch would take weeks.

Mathlib is large (git clone, about 5 GB of prebuilt `.olean` files). It also decides the Lean
version: a package that requires Mathlib must use exactly the `lean-toolchain` of the Mathlib tag
it pins. If we waited until Phase 5 to decide, we would probably be forced into a toolchain bump then.

## Decision
- The root package `qedshare` (library `QedShare`, executable `qedshare`) has **no** Mathlib
  dependency. Anyone who builds the CLI or uses the library from Reservoir never downloads Mathlib.
- A second Lake package in `proofs/` (library `QedShareProofs`) depends on `qedshare` (by local
  path) and on Mathlib. It contains:
  - the `Field GF256` instance, which connects our field to Mathlib's algebra hierarchy,
  - the connection between our list polynomials and Mathlib's `Polynomial GF256`,
  - `interpolate_correct` and `combine_split`,
  - `Axioms.lean`, which audits **every** headline theorem (it can import both packages).
- Proofs that do not need Mathlib stay in the root package next to the code they talk about.
  This covers the field laws, `mul_eq_mulSpec`, `split_*`, `perfect_secrecy` (see `03-theorems.md`)
  and `decode_encode`.
- `lean-toolchain` is the same in both packages. We only ever pin a Lean version that has a matching
  Mathlib tag (e.g. `v4.36.0`). A toolchain bump updates both, in one commit.

## Consequences
- ✅ The hardest proof reuses a well-tested library instead of a hand-made polynomial theory.
- ✅ The CLI build stays small and fast; Mathlib never enters the executable's dependency tree.
- ✅ Mathlib uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), so it does
  not grow the axiom base beyond what `03-theorems.md` lists.
- ⚠️ Two Lake packages and two CI jobs. The proofs job uses `lake exe cache get` to download Mathlib's
  prebuilt files.
- ⚠️ `combine_split` is proved about the **root** package's `combine`, so the proofs package must
  never redefine core functions. It only states theorems about them.
- ⚠️ Toolchain bumps must wait for a Mathlib tag for the new Lean version.
