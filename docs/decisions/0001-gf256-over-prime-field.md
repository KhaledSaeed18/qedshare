# ADR 0001 — Use GF(2⁸) instead of a prime field

- Status: Accepted
- Date: 2026-12-03

## Context
Shamir's scheme works over any finite field. Options: a large prime field `ℤ/pℤ`, or GF(2⁸) applied byte by byte.

## Decision
Use **GF(2⁸)** with the AES reduction polynomial `0x11B`, splitting each secret byte independently
with shared share indices.

## Consequences
- ✅ No big-integer arithmetic; secrets of any length; share size equals secret size.
- ✅ Field is finite and tiny (256 elements) → many facts provable by `decide` / `bv_decide`.
- ✅ Overlaps with AES material (CENG625).
- ⚠️ At most 255 shares (`x ∈ 1…255`).
- ⚠️ Must avoid table-based multiply for side-channel reasons → constant-time implementation + equivalence proof.
