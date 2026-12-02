# References

## Core
- Adi Shamir, "How to Share a Secret", Communications of the ACM 22(11), 1979.
- FIPS 197 (AES) — GF(2⁸) arithmetic, `xtime`, the `0x11B` polynomial.
- Paul Feldman, "A Practical Scheme for Non-interactive Verifiable Secret Sharing", FOCS 1987 (v2).

## Lean
- Lean language reference — https://lean-lang.org/doc/reference/latest/
- Functional Programming in Lean — https://lean-lang.org/functional_programming_in_lean/
- Theorem Proving in Lean 4 — https://lean-lang.org/theorem_proving_in_lean4/
- `bv_decide` docs — https://lean-lang.org/doc/api/Lean/Elab/Tactic/BVDecide.html
- Reservoir (package registry) — https://reservoir.lean-lang.org/
- Mathlib `Lagrange` (interpolation over a field) — https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Lagrange.html
- `leanprover/lean-action` (CI) — https://github.com/leanprover/lean-action

## Prior art (Lean crypto)
- LeanSha256 — https://reservoir.lean-lang.org/@etheorem/LeanSha256
- gdncc/Cryptography (SHA-3 in Lean 4) — https://github.com/gdncc/cryptography
- joehendrix/lean-crypto — https://github.com/joehendrix/lean-crypto

## Prior art (Shamir in Lean: math-level formalizations, not executable tools)
- K. W. Shum, C. W. Sung, "A Lean Formalization of Perfect Secret Sharing and Secure Distributed
  Matrix Multiplication": https://github.com/wkshum/SecretSharingScheme (Lean + Mathlib, Apache-2.0)
- Vocdoni, masked Shamir shares: https://github.com/vocdoni/masked-shamir-shares-lean. Correctness
  and privacy over an abstract field; privacy is proved with a shift bijection (`Shamir.privacyEquiv`),
  the same idea as our `perfect_secrecy`.
- Low-randomness physical-probing-resilient Shamir: https://github.com/kingroryg/low-random-sss

## Prior art (Shamir tools, for comparison)
- Freedom of the Press Foundation, Sunder: https://github.com/freedomofpress/sunder (desktop app)
- HashiCorp Vault `shamir` package (GF(2⁸), Go)
- SLIP-0039 (Shamir backup for wallets, mnemonic shares)
