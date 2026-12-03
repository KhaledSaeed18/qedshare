# qedshare

[![CI](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml/badge.svg)](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml)
[![API docs](https://github.com/KhaledSaeed18/qedshare/actions/workflows/docs.yml/badge.svg)](https://khaledsaeed18.github.io/qedshare/)

*Pronounced "Q-E-D share". Q.E.D. is how a proof ends.*

A **formally verified Shamir's Secret Sharing tool**, written in [Lean 4](https://lean-lang.org).

Split a secret (a password-manager master key, an SSH key, a wallet seed) into `n` shares so that
**any `k` shares rebuild it** and **any `k − 1` shares reveal nothing at all** — and have the
important guarantees checked by Lean's kernel as theorems, not just by tests.

> **Status:** 🚧 Early development. The CLI works and all the guarantees below are proven (no
> `sorry`; CI fails on any). It has not been audited. Do not use for real secrets yet.

---

## Why

Shamir's Secret Sharing is simple math, but implementations break in small, dangerous ways:
handing out the share at `x = 0` (which *is* the secret), forcing the top random coefficient to be
nonzero, accepting duplicate shares, mixing shares from different splits, or leaking secret bytes
through timing in table-based field arithmetic.

This project's goal is a small, usable CLI where the logical failure modes are **proven
impossible**. Timing is handled with branch-free, table-free arithmetic: best effort, not proven.

### How this differs from existing Lean work

Shamir's scheme has already been formalized in Lean + Mathlib, as math about an abstract field
(for example [wkshum/SecretSharingScheme](https://github.com/wkshum/SecretSharingScheme) and
[vocdoni/masked-shamir-shares-lean](https://github.com/vocdoni/masked-shamir-shares-lean)).
`qedshare` is not another formalization of the math. It is a **verified implementation you can
actually run**: byte-level GF(2⁸) arithmetic with a constant-time multiply proven equal to the
textbook one, a concrete share format, and a CLI. The theorems are about the exact code that the
executable runs.

## Guarantees

| # | Guarantee | Theorems | Status |
|---|-----------|----------|--------|
| 1 | GF(2⁸) arithmetic satisfies the field laws | `GF256.add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_add`, `mul_inv`, … | ✅ proven |
| 2 | Constant-time multiply ≡ textbook multiply, for every input | `GF256.mul_eq_mulSpec` | ✅ proven |
| 3 | `split` never emits a share at `x = 0`, and all indices are distinct | `Shamir.split_no_zero_index`, `split_distinct_indices`, `split_length` | ✅ proven |
| 4 | Any `k` or more distinct shares from one split reconstruct the exact secret | `Shamir.combine_split` (from `Poly.interpolate_correct`, with Mathlib's Lagrange interpolation) | ✅ proven |
| 5 | Any `k − 1` shares are equally consistent with every possible secret (perfect secrecy) | `Shamir.perfect_secrecy` (bijection form), `perfect_secrecy_card` + `validRand_finite` (counting form) | ✅ proven |
| 6 | Invalid parameters, duplicate shares, too few shares and `x = 0` are rejected | `Shamir.Params.mk?_isSome_iff`, `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index` | ✅ proven |
| 7 | Share encoding round-trips (`decode ∘ encode = id`) | `Encoding.decode_encode`, `stripTag_withTag` | ✅ proven |

All names are in the `QedShare` namespace. Each one is in the
[API docs](https://khaledsaeed18.github.io/qedshare/) with its exact statement, a plain-English
doc comment and a link to its source. (`combine_split`, `interpolate_correct` and
`perfect_secrecy_card` need Mathlib, so they live in [`proofs/`](proofs/), which the API docs do
not cover.)

**Perfect secrecy, in one paragraph.** For a set `T` of at most `k − 1` share indices and two
secrets `s`, `s'`, take `g(x) = Πₜ∈T (1 + x·t⁻¹)`: `g(0) = 1` and `g(t) = 0` on `T`. Mapping each
byte's random polynomial `f` to `f + (s + s')·g` turns a split of `s` into a split of `s'` with
the same shares on `T`, and doing it twice gives back the original (characteristic 2). So it is a
bijection on the randomness, and every view of `k − 1` shares is produced equally often from `s`
and from `s'`. The theorem quantifies over **all** randomness, so a `split` that forced a nonzero
top coefficient would not satisfy it.

## What you have to trust

"Proven" means checked by Lean's kernel, relative to this trusted base:

- The Lean kernel and compiler, and the C toolchain.
- The OS random number generator: `IO.getRandomBytes`, which reads `/dev/urandom` on macOS and
  Linux (`BCryptGenRandom` on Windows). The theorems assume the randomness is uniform.
- One auxiliary axiom per `bv_decide` call (`<theorem>._native.bv_decide.ax_…`). `bv_decide` gets
  an LRAT certificate from a SAT solver and checks it with compiled code; the axiom records that
  the checker accepted it. So we trust the compiled checker, not the SAT solver.
- Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- The compiler's `@[csimp]` substitution: it swaps a definition for a version that a checked
  theorem proves equal (part of trusting the compiler, listed for transparency).
- Mathlib's definitions of `Polynomial` and `Lagrange` (we trust that they mean what they say).

[`proofs/QedShareProofs/Axioms.lean`](proofs/QedShareProofs/Axioms.lean) prints the axioms of every
headline theorem and **fails the build** on anything outside this list (`sorry`, `native_decide`,
or a user `axiom`). CI runs it on every push.

**Not proven:** the CLI glue (argument parsing, files, stdin/stdout; tested, including an
end-to-end round trip in CI), and timing side channels (the arithmetic is branch-free and
table-free, but constant time is not proven).

## Threat model

| Attacker | Defence |
|----------|---------|
| Holds up to `k − 1` shares | Perfect secrecy (`perfect_secrecy`, `perfect_secrecy_card`) |
| Supplies a corrupted or mistyped share | Per-share CRC-32 rejects it before combining (catches accidents, not attacks) |
| Mixes shares from two different splits | Random set id in every share; a mismatch is rejected |
| Supplies duplicate shares, too few shares, or `x = 0` | `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index` |
| A wrong share set gets past the checks above | CRC-32 tag over the secret, split together with it, is checked after combining |
| Measures timing of `split` / `combine` | Branch-free, table-free GF(2⁸) `add`/`mul` on secret data (best effort, not proven) |
| Reads shell history or the process list | The secret is never a command-line argument: stdin or a file only |

Only the secret bytes, the random coefficients and the share payloads are secret. Share indices,
`k`, `n`, the set id and the checksums are public, so `inv` (applied only to share indices) does not
need to be constant-time (it is anyway).

**Out of scope:** shareholders who deliberately forge valid-looking shares (CRC-32 is not a MAC;
this needs verifiable secret sharing, e.g. Feldman, planned for v2); a compromised OS, RNG,
compiler or machine; the secret staying in memory or swap after exit; physical side channels.

## Usage

```sh
# Split a secret into 5 shares; any 3 rebuild it. Shares are printed one per line.
qedshare split --threshold 3 --shares 5 < secret.txt > shares.txt

# ...or write share-1.txt … share-5.txt (owner read/write only) into a directory.
qedshare split -k 3 -n 5 --in secret.txt --out-dir shares/

# Rebuild from any 3 shares (files, or one share per line on stdin).
qedshare combine shares/share-1.txt shares/share-3.txt shares/share-5.txt > secret.txt
```

`combine` refuses too few shares, duplicates, shares from different splits and damaged shares,
and checks a CRC-32 tag over the secret after rebuilding it. `qedshare --help` (or
`qedshare split --help`) lists every option, with examples and exit codes (`0` success, `1` error,
`2` bad usage).

Secrets can be up to **1 MiB** (a 1 MiB split or combine takes well under a second). Shamir sharing
is meant for keys and passwords; to protect a large file, encrypt it and split the key.

### Share format

```
qs1-<setid>-<k>-<x>-<payload>-<checksum>      e.g. qs1-6385dd25-03-01-c94e2656…-1a2b3c4d
```

| Field | Meaning |
|-------|---------|
| `qs1` | Format tag and version |
| `setid` | 4 random bytes, the same for all shares of one split |
| `k` | Threshold (1 byte) |
| `x` | Share index, `1…255`, never `0` (1 byte) |
| `payload` | `f(x)` for each byte of `secret ‖ tag`, where `tag = CRC-32(secret)` |
| `checksum` | CRC-32 over `setid ‖ k ‖ x ‖ payload`; detects corruption of this share |

Every field is lowercase hex; decoding also accepts uppercase. `n` is not stored (combining does
not need it).

## Design

```
Field  →  Poly  →  Shamir  →  Encoding  →  QedShareCli     root package `qedshare` (no Mathlib)
(pure)    (pure)   (pure)     (pure)       (IO)
                                                ↑
                         proofs/  (package `qedshareProofs`, uses Mathlib)
```

- **Pure core, thin IO shell.** `QedShare/` has no `IO`. Randomness is an *argument* to `split`,
  so theorems can quantify over every possible random choice. Only `QedShareCli/` reads files,
  stdin and the OS RNG.
- **Spec next to implementation.** The constant-time multiply sits next to a readable textbook
  version (`mulSpec`), with a theorem that they agree on all 65,536 inputs.
- **Fast paths proved equal to the spec (`@[csimp]`).** The definitions the proofs talk about are
  written for clarity (lists, plain recursion), which would make large inputs slow or overflow the
  stack. Where that matters (`interpolateShares`, hex `encode`/`decode`, the share parser's
  `splitDash`), a loop or array version sits next to it with a theorem `spec = fast` marked
  `@[csimp]`, so the compiler runs the fast version and every theorem still holds for it.
- **`GF256` is its own type** wrapping `UInt8`, so byte arithmetic (`+` mod 256) can never be used
  by mistake where field arithmetic (XOR) was meant.
- **Mathlib only in `proofs/`.** Building or using the CLI never downloads Mathlib. `proofs/`
  states theorems about the root package's definitions and never redefines them.
- **`mul_assoc`.** A direct `bv_decide` (24 input bits) timed out. The proof splits `a` into its 8
  bits, uses linearity of multiplication over XOR, and proves the single-bit case with `bv_decide`.

## Building

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none   # installs elan
lake build --wfail                                 # library + CLI; warnings (incl. sorry) are errors
lake exe qedshare --help
lake test                                          # known-answer, round-trip and negative tests
cd proofs && lake exe cache get && lake build --wfail   # Mathlib proofs + axiom audit (slow first time)
cd docbuild && lake build QedShare:docs QedShareCli:docs # API docs → docbuild/.lake/build/doc
```

The Lean version is pinned in `lean-toolchain` (the same in the root, `proofs/` and `docbuild/`).
CI builds the root package with `--wfail`, runs the tests and an end-to-end split/combine round
trip, and builds `proofs/` including the axiom audit. The API docs are rebuilt and published to
GitHub Pages on every push that changes the code.

## License

[Apache License 2.0](LICENSE), the same license as Lean core and Mathlib.
