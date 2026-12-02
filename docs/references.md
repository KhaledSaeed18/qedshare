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

## Prior art (Lean crypto)
- LeanSha256 — https://reservoir.lean-lang.org/@etheorem/LeanSha256
- gdncc/Cryptography (SHA-3 in Lean 4) — https://github.com/gdncc/cryptography
- joehendrix/lean-crypto — https://github.com/joehendrix/lean-crypto

## Prior art (Shamir tools, for comparison)
- HashiCorp Vault `shamir` package (GF(2⁸), Go)
- SLIP-0039 (Shamir backup for wallets, mnemonic shares)
