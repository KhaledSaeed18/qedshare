# Overview

## Problem

You have one secret that must not be lost and must not be held by any single person or place:
a password-manager master key, an SSH/GPG key, a wallet seed, a root credential.

Copying it everywhere increases theft risk. Keeping one copy increases loss risk.
Shamir's Secret Sharing solves both: split into `n` shares, any `k` rebuild, fewer than `k` reveal nothing.

## What is new here

Lean formalizations of Shamir's scheme already exist, but they are math about abstract fields
(`references.md`). This project verifies an **executable tool**: byte-level GF(2⁸), a constant-time
multiply, a share format and a CLI, with the theorems stated about the code that actually runs.

## Goals

1. A **usable CLI**: `split` and `combine`, readable share text, clear errors.
2. **Proven core guarantees** (see `03-theorems.md`): correct reconstruction, perfect secrecy below
   threshold, no `x = 0` share, valid parameters only, encoding round-trip.
3. **Side-channel awareness**: constant-time GF(2⁸) arithmetic, proven equal to the textbook spec.
4. **Honest documentation** of exactly what is and is not proven.
5. A clean public repo: CI, generated API docs, Reservoir listing.

## Non-goals (v1)

- Verifiable secret sharing (Feldman/Pedersen) — candidate for v2.
- Encryption of shares at rest, GUI, network distribution of shares.
- Compatibility with other tools' share formats (maybe later; see `06-share-format.md`).
- A verified compiler or verified RNG — these are trusted, see `04-threat-model.md`.

## Success criteria

- `lake build` passes with zero `sorry` on `main`.
- All theorems in `03-theorems.md` marked ✅.
- CI green, docs published, tagged release (first release: `v0.2.0`).
