# Threat model

## Assets

- The secret (bytes).
- The shares (each one alone must leak nothing).

## Attacker capabilities we defend against

| Attacker | Defence |
|----------|---------|
| Holds up to `k − 1` shares | Perfect secrecy (theorem `perfect_secrecy`) |
| Supplies a corrupted / mistyped share | Checksum rejects it before combining |
| Mixes shares from two different splits | Random set id in every share; mismatch rejected |
| Supplies duplicate shares | `combine_rejects_duplicates` |
| Measures timing of `split` / `combine` | Branch-free, table-free GF(2⁸) arithmetic (best effort, not proven) |

## Out of scope (v1)

- **Malicious shareholders forging valid-looking shares** to make `combine` output a wrong secret.
  Needs verifiable secret sharing (Feldman) → v2.
- Compromised OS, RNG, compiler, or the machine running `split`.
- Secret remaining in memory / swap after the process exits.
- Physical side channels (power, EM).

## Known classic implementation bugs this project rules out

- Issuing the share at `x = 0` (it equals the secret).
- Reusing random coefficients across bytes or runs (randomness is fresh per byte; documented and tested).
- Accepting `k > n`, `k < 2`, or `n > 255`.
- Table-based field multiply on secret data (timing leaks).
