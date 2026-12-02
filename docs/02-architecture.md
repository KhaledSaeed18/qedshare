# Architecture

## Layers (one-way dependencies)

```
Field  →  Poly  →  Shamir  →  Encoding  →  Cli
(pure)    (pure)   (pure)     (pure)       (IO)
```

| Layer | Responsibility |
|-------|----------------|
| `Field` | GF(2⁸): `add`, `mul` (constant-time), `mulSpec` (textbook), `inv`, field-law theorems |
| `Poly` | Polynomial as coefficient list, Horner `eval`, Lagrange `interpolateAtZero` |
| `Shamir` | `Params` (validated `k`, `n`), `split`, `combine`, the security theorems |
| `Encoding` | Share ⇄ text (version, set id, threshold, index, payload, checksum) |
| `Cli` | Argument parsing, file/stdin IO, OS randomness, error messages |

**Rule:** randomness is an *input* to `split` (a `ByteArray` of coefficients), never produced inside
the core. This keeps `split` pure and lets theorems quantify over *all* possible random choices.

## Planned folder layout

```
.
├── LeanShamir.lean            # library root (re-exports)
├── LeanShamir/
│   ├── Field/                 # GF(2⁸) ops + spec + proofs
│   ├── Poly/                  # Horner, Lagrange
│   ├── Shamir/                # Params, split, combine
│   ├── Encoding/              # share text format
│   └── Proofs/                # headline theorems, Axioms.lean audit
├── Cli/                       # Main.lean, arg parsing, IO
├── Tests/                     # known-answer + round-trip + negative tests
├── docs/                      # planning + design docs
├── lakefile.toml              # (Phase 0)
└── lean-toolchain             # (Phase 0)
```

## Key types (sketch — refine during implementation)

```lean
abbrev GF := UInt8                       -- or BitVec 8; decide in Phase 1

structure Params where
  k : Nat
  n : Nat
  hk : 2 ≤ k
  hkn : k ≤ n
  hn : n ≤ 255

structure Share where
  x : GF                                 -- never 0 (proven)
  ys : ByteArray                         -- one byte per secret byte
```

Open question: `UInt8` (fast, idiomatic) vs `BitVec 8` (best `bv_decide` support).
Likely answer: implement over `UInt8`, prove via its `toBitVec`. Record the decision as an ADR.
