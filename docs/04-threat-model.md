# Threat model

## Assets

- The secret (bytes).
- The shares (each one alone must leak nothing).

## Which values are secret

| Value | Secret? |
|-------|---------|
| Secret bytes, random polynomial coefficients | Yes |
| Share payloads `yᵢ` | Yes (any `k` of them together reveal the secret) |
| Share indices `xᵢ`, threshold `k`, count `n`, set id, checksums | No (public metadata) |

Only secret values need constant-time handling. In practice that means GF(2⁸) `add` and `mul`;
`inv` is only applied to public `xᵢ` (see `02-architecture.md`).

## Attacker capabilities we defend against

| Attacker | Defence |
|----------|---------|
| Holds up to `k − 1` shares | Perfect secrecy (theorems `perfect_secrecy`, `perfect_secrecy_card`) |
| Supplies a corrupted / mistyped share | Per-share CRC-32 rejects it before combining (catches accidents, not attacks) |
| Mixes shares from two different splits | Random set id in every share; a mismatch is rejected |
| Supplies duplicate shares, too few shares, or `x = 0` | `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index` |
| A wrong share set gets past the checks above | CRC-32 tag on the secret, split together with it, is checked after combining |
| Measures timing of `split` / `combine` | Branch-free, table-free GF(2⁸) `add`/`mul` on secret data (best effort, not proven) |
| Reads shell history or the process list | The CLI never accepts the secret as a command-line argument: stdin or a file only |

## Randomness

`split` needs `(len(secret) + 4) · (k − 1)` random coefficient bytes, plus 4 bytes for the set id.
The CLI gets them from Lean's `IO.getRandomBytes`. In Lean v4.36.0 (`src/runtime/io.cpp`) that
reads `/dev/urandom` on macOS and Linux, and calls `BCryptGenRandom` on Windows. Both are the
operating system's cryptographically secure generators. (Lean's docstring says the function is "not
guaranteed to be cryptographically secure"; that is a general caveat, and the implementation above
is what we rely on.) Random bytes are used directly as GF(2⁸) coefficients, so there is no modulo
bias. Every run fetches fresh randomness.

## Out of scope (v1)

- **Malicious shareholders forging valid-looking shares** to make `combine` output a wrong secret.
  CRC-32 is not a MAC, so a deliberate forger can fix up the checksums. Stopping this needs
  verifiable secret sharing (Feldman) → v2.
- Compromised OS, RNG, compiler, or the machine running `split`.
- Secret remaining in memory / swap after the process exits. Lean has no reliable way to wipe
  memory, because `ByteArray`s are reference-counted and may be copied.
- Physical side channels (power, EM).

## Known classic implementation bugs this project rules out

- Issuing the share at `x = 0` (it equals the secret): `split_no_zero_index`.
- Forcing the top random coefficient to be nonzero. This sounds harmless, but it makes some
  secrets more likely than others given `k − 1` shares. `perfect_secrecy` holds for *all*
  randomness, so it rules this out.
- Reusing random coefficients across bytes or runs. Each byte gets its own fresh coefficients; the
  CLI fetches new OS randomness on every run (documented and tested, not proven).
- Accepting `k > n`, `k < 2`, or `n > 255`: `Params.mk?_isSome_iff`.
- Using `+`/`*` on raw bytes where field operations were meant: ruled out by the `GF256` wrapper
  type (ADR 0005).
- Table-based field multiply on secret data (timing leaks).
