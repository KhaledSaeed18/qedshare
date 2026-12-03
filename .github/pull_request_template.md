## What and why

<!-- What does this change, and why? Link the issue it fixes, if any (for example "Fixes #12"). -->

## Checklist

- [ ] `lake build --wfail` passes (no warnings, no `sorry`)
- [ ] `lake test` passes, with tests added for new behavior
- [ ] If `proofs/` or a theorem's statement changed: `cd proofs && lake build --wfail` passes
- [ ] New headline theorems are in the README "Guarantees" table and have an `#audit_axioms` line
      in `proofs/QedShareProofs/Axioms.lean`
- [ ] The README claims nothing that is not proven
- [ ] `QedShare/` stays pure (no `IO`), and the root package does not import Mathlib
- [ ] No secret-dependent branches or table lookups; no secrets in errors or logs
- [ ] Public definitions and theorems have doc comments
- [ ] Conventional commit messages (`feat:`, `fix:`, `proof:`, `docs:`, ...); `CHANGELOG.md`
      updated under `[Unreleased]` for user-visible changes
