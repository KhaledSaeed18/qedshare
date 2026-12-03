# Architecture

## Layers (one-way dependencies)

```
Field  →  Poly  →  Shamir  →  Encoding  →  QedShareCli  root package `qedshare` (no Mathlib)
(pure)    (pure)   (pure)     (pure)       (IO)
                                                  ↑
                               proofs/  (package `QedShareProofs`, uses Mathlib, ADR 0004)
```

| Layer | Responsibility |
|-------|----------------|
| `Field` | GF(2⁸): `add`, `mul` (constant-time), `mulSpec` (textbook), `inv`, field-law theorems |
| `Poly` | Polynomial as coefficient list, Horner `eval`, Lagrange `interpolateAtZero`, `eval_mul` |
| `Shamir` | `Params` (validated `k`, `n`), `split`, `combine`, `perfect_secrecy` |
| `Encoding` | Share ⇄ text (version, set id, threshold, index, payload, checksum) |
| `QedShareCli` | Argument parsing, file/stdin IO, OS randomness, error messages |
| `proofs/` | `Field GF256` instance, bridge to Mathlib `Polynomial`, `interpolate_correct`, `combine_split`, `perfect_secrecy_card`, axiom audit |

**Rule:** randomness is an *input* to `split` (one list of random coefficients per secret byte),
never produced inside the core. This keeps `split` pure and lets theorems quantify over *all*
possible random choices.

## Which data is secret

Constant-time code is only needed where secret data goes (see `04-threat-model.md`):

| Value | Secret? | Operations it goes through |
|-------|---------|----------------------------|
| secret bytes, random coefficients | yes | `add`, `mul` (by public `x`) in Horner |
| share payloads `yᵢ` | yes (together) | `add`, `mul` (by public Lagrange weights) |
| share indices `xᵢ`, `k`, `n`, set id | no | `inv`, `mul` to build Lagrange weights |

So `mul` and `add` must be branch-free and table-free. `inv` is only ever applied to public `xᵢ`
values, so it does not need to be constant-time (it still is, as `a²⁵⁴`, because that is simplest
to prove).

## Folder layout

```
.
├── QedShare.lean              # library root (re-exports)
├── QedShare/
│   ├── Field/                 # GF(2⁸) ops + spec + proofs
│   ├── Poly/                  # Horner, Lagrange
│   ├── Shamir/                # Params, split, combine, perfect_secrecy
│   └── Encoding/              # share text format
├── QedShareCli/               # Main.lean, arg parsing, IO
├── Tests/                     # known-answer + round-trip + negative tests
├── proofs/                    # separate Lake package, requires qedshare + Mathlib
│   ├── QedShareProofs/        # Field, PolyBridge, Interpolate, CombineSplit, SecrecyCard, Axioms
│   ├── lakefile.toml
│   └── lean-toolchain         # same version as the root one
├── docbuild/                  # nested Lake package: doc-gen4 API docs (requires qedshare)
├── docs/                      # planning + design docs
├── lakefile.toml
└── lean-toolchain
```

## Key types

```lean
namespace QedShare

structure GF256 where                    -- ADR 0005: a wrapper type, NOT `abbrev GF := UInt8`
  val : UInt8
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Params where
  k : Nat
  n : Nat
  hk : 2 ≤ k
  hkn : k ≤ n
  hn : n ≤ 255

structure Share where
  x : GF256                              -- never 0 (proven)
  ys : List GF256                        -- one value per secret byte
```

Payloads are `List GF256` in the core, not `ByteArray`: lists are far easier to reason about in
proofs, and secrets are short. The CLI converts at the IO boundary.

The representation question (`UInt8` vs `BitVec 8`) is settled by ADR 0005.
