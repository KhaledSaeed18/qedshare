# ADR 0002 — Pure core, randomness as input

- Status: Accepted
- Date: 2026-12-03

## Context
Theorems about `split` must hold for every possible random choice. If `split` fetched randomness
itself (in `IO`), it would be hard to state and prove anything about it.

## Decision
`split` is a pure function taking the random coefficients as an explicit argument.
Only the CLI layer calls the OS RNG and passes bytes in.

## Consequences
- ✅ Theorems quantify over all randomness: "for every choice of coefficients…".
- ✅ Deterministic tests: fixed coefficient bytes → fixed shares.
- ⚠️ The CLI must be reviewed to ensure it always passes fresh randomness of the right length
  (covered by tests, not proofs).
