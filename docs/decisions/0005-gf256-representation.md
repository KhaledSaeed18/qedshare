# ADR 0005 — Represent GF(2⁸) as a structure wrapping `UInt8`

- Status: Accepted
- Date: 2026-12-03

## Context
A GF(2⁸) element is one byte. There were three options:

1. `abbrev GF := UInt8`. Short, but an `abbrev` is only a second name: `UInt8`'s own `+` and `*`
   (addition and multiplication mod 256) would still apply. So `a + b` would silently be byte
   addition instead of XOR. This is the most dangerous kind of bug, because it type-checks and
   produces plausible output.
2. `BitVec 8`. This has the best `bv_decide` support, but it is slower at runtime and awkward to
   use with `ByteArray`.
3. `structure GF256 where val : UInt8`. This is a new type. We give it our own `Add`, `Mul`, `Inv`,
   `OfNat` and `DecidableEq` instances, so UInt8 arithmetic cannot leak through.

## Decision
Option 3:

```lean
namespace QedShare
structure GF256 where
  val : UInt8
  deriving DecidableEq, Repr, Inhabited
```

- `add a b := ⟨a.val ^^^ b.val⟩`, `mul` = the constant-time `xtime` version, `mulSpec` = the textbook
  version.
- Proofs unfold to `UInt8` (and through `UInt8.toBitVec` to `BitVec 8` where needed). `bv_decide`
  handles `UInt8` goals directly.
- Converting to and from bytes in `ByteArray` is just `⟨b⟩` / `.val`.

## Consequences
- ✅ GF arithmetic and byte arithmetic cannot be mixed by accident; the type checker catches it.
- ✅ No runtime cost: Lean's compiler represents a structure with one scalar field as the bare
  field (`uint8_t` in C).
- ✅ The `proofs/` package can put a Mathlib `Field GF256` instance on exactly this type.
- ⚠️ A little boilerplate (instances, `ext` lemma, `Fintype`/`decide` enumeration over 256 values).
