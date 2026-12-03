import QedShare.Field.Mul

/-!
# GF(2¹²⁸) as a tower of quadratic extensions over GF(2⁸)

```
GF(2¹⁶)  = GF(2⁸)[y₁]  / (y₁² + y₁ + c₁)
GF(2³²)  = GF(2¹⁶)[y₂] / (y₂² + y₂ + c₂)
GF(2⁶⁴)  = GF(2³²)[y₃] / (y₃² + y₃ + c₃)
GF(2¹²⁸) = GF(2⁶⁴)[y₄] / (y₄² + y₄ + c₄)
```

The AMD tag uses this field to detect forged shares
([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)). Each step is the
same construction, so there is one generic type, `Quad K`: an element `lo + hi·y` stored as the
pair `(lo, hi)`. An element of GF(2¹²⁸) is 16 bytes, and those bytes are its coordinates over
GF(2⁸). That matters for the AMD proof: multiplying every byte by the same `a ∈ GF(2⁸)`
(which is what a forger can do to the rebuilt secret) is multiplication by `a` in the field.

The constants are `c₁ = 0x20` and `cₙ = 0x20 · y₁ ⋯ yₙ₋₁`: in each case the top coordinate is
`0x20` and the rest are zero. Each has trace 1 over GF(2), which is what makes `y² + y + c`
irreducible, so each step is a field. That proof lives in `proofs/` (it needs Mathlib's finite
field theory); here we define the arithmetic and `trace`.

Only `+` and `×` are needed at runtime, both built from the constant-time GF(2⁸) multiply:
no branches, no tables, no inverse.
-/

namespace QedShare

/-- The constant `c` of the quadratic step on top of `K`: the next field is
`K[y] / (y² + y + c)`. -/
class TowerStep (K : Type) where
  /-- The constant term of the defining polynomial `y² + y + c`. -/
  c : K

/-- Fixed-width byte coordinates of a tower field: GF(2⁸) is 1 byte, each step doubles it.
`scale a` multiplies every byte by `a ∈ GF(2⁸)`. -/
class ByteCoords (K : Type) where
  /-- Number of bytes. -/
  width : Nat
  /-- The bytes (coordinates over GF(2⁸)), lowest coordinate first. -/
  toBytes : K → List GF256
  /-- Read an element from the first `width` bytes (missing bytes count as `0`). -/
  ofBytes : List GF256 → K
  /-- Multiply every byte by `a`. -/
  scale : GF256 → K → K
  /-- `toBytes` always gives `width` bytes. -/
  length_toBytes : ∀ x, (toBytes x).length = width
  /-- Reading back the bytes gives the element. -/
  ofBytes_toBytes : ∀ x, ofBytes (toBytes x) = x
  /-- `scale a` multiplies every byte by `a`. -/
  toBytes_scale : ∀ a x, toBytes (scale a x) = (toBytes x).map (a * ·)

/-- An element `lo + hi·y` of the quadratic extension `K[y] / (y² + y + c)`. -/
structure Quad (K : Type) where
  /-- The constant coordinate. -/
  lo : K
  /-- The coordinate of `y`. -/
  hi : K
  deriving DecidableEq, Repr, Inhabited

namespace Quad

variable {K : Type}

/-- Two elements are equal when both coordinates are. -/
@[ext] theorem ext {a b : Quad K} (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance [Zero K] : Zero (Quad K) := ⟨⟨0, 0⟩⟩
instance [Zero K] [One K] : One (Quad K) := ⟨⟨1, 0⟩⟩

/-- Addition is coordinate-wise (XOR of all bytes). -/
def add [Add K] (a b : Quad K) : Quad K := ⟨a.lo + b.lo, a.hi + b.hi⟩

instance [Add K] : Add (Quad K) := ⟨add⟩

/-- Multiplication in `K[y] / (y² + y + c)`, with three multiplications in `K` (Karatsuba) plus
one by `c`:
`(a₀ + a₁y)(b₀ + b₁y) = a₀b₀ + a₁b₁c + (a₀b₁ + a₁b₀ + a₁b₁) y`, using `y² = y + c` and
`a₀b₁ + a₁b₀ + a₁b₁ = (a₀ + a₁)(b₀ + b₁) + a₀b₀` in characteristic 2. -/
def mul [Add K] [Mul K] [TowerStep K] (a b : Quad K) : Quad K :=
  let m0 := a.lo * b.lo
  let m1 := a.hi * b.hi
  let m2 := (a.lo + a.hi) * (b.lo + b.hi)
  ⟨m0 + m1 * TowerStep.c, m2 + m0⟩

instance [Add K] [Mul K] [TowerStep K] : Mul (Quad K) := ⟨mul⟩

/-- The coordinates of a sum. -/
@[simp] theorem add_lo [Add K] (a b : Quad K) : (a + b).lo = a.lo + b.lo := rfl
/-- The coordinates of a sum. -/
@[simp] theorem add_hi [Add K] (a b : Quad K) : (a + b).hi = a.hi + b.hi := rfl
/-- The coordinates of a product. -/
theorem mul_lo [Add K] [Mul K] [TowerStep K] (a b : Quad K) :
    (a * b).lo = a.lo * b.lo + a.hi * b.hi * TowerStep.c := rfl
/-- The coordinates of a product. -/
theorem mul_hi [Add K] [Mul K] [TowerStep K] (a b : Quad K) :
    (a * b).hi = (a.lo + a.hi) * (b.lo + b.hi) + a.lo * b.lo := rfl
/-- The coordinates of `0`. -/
@[simp] theorem zero_lo [Zero K] : (0 : Quad K).lo = 0 := rfl
/-- The coordinates of `0`. -/
@[simp] theorem zero_hi [Zero K] : (0 : Quad K).hi = 0 := rfl
/-- The coordinates of `1`. -/
@[simp] theorem one_lo [Zero K] [One K] : (1 : Quad K).lo = 1 := rfl
/-- The coordinates of `1`. -/
@[simp] theorem one_hi [Zero K] [One K] : (1 : Quad K).hi = 0 := rfl

/-- Bytes of `lo`, then bytes of `hi`. -/
instance [ByteCoords K] : ByteCoords (Quad K) where
  width := 2 * ByteCoords.width K
  toBytes x := ByteCoords.toBytes x.lo ++ ByteCoords.toBytes x.hi
  ofBytes bs := ⟨ByteCoords.ofBytes (bs.take (ByteCoords.width K)),
    ByteCoords.ofBytes (bs.drop (ByteCoords.width K))⟩
  scale a x := ⟨ByteCoords.scale a x.lo, ByteCoords.scale a x.hi⟩
  length_toBytes x := by simp [ByteCoords.length_toBytes]; omega
  ofBytes_toBytes x := by
    simp [List.take_left' (ByteCoords.length_toBytes x.lo),
      List.drop_left' (ByteCoords.length_toBytes x.lo), ByteCoords.ofBytes_toBytes]
  toBytes_scale a x := by simp [ByteCoords.toBytes_scale]

end Quad

namespace GF256

/-- GF(2⁸) is one byte. -/
instance : ByteCoords GF256 where
  width := 1
  toBytes x := [x]
  ofBytes bs := bs.headD 0
  scale a x := a * x
  length_toBytes _ := rfl
  ofBytes_toBytes _ := rfl
  toBytes_scale _ _ := rfl

end GF256

/-- GF(2¹⁶) = GF(2⁸)[y₁] / (y₁² + y₁ + c₁). -/
abbrev GF2_16 := Quad GF256
/-- GF(2³²) = GF(2¹⁶)[y₂] / (y₂² + y₂ + c₂). -/
abbrev GF2_32 := Quad GF2_16
/-- GF(2⁶⁴) = GF(2³²)[y₃] / (y₃² + y₃ + c₃). -/
abbrev GF2_64 := Quad GF2_32
/-- GF(2¹²⁸) = GF(2⁶⁴)[y₄] / (y₄² + y₄ + c₄): 16 bytes. -/
abbrev GF2_128 := Quad GF2_64

/-- `c₁ = 0x20`. -/
instance : TowerStep GF256 := ⟨⟨0x20⟩⟩
/-- `c₂ = 0x20 · y₁`. -/
instance : TowerStep GF2_16 := ⟨⟨0, ⟨0x20⟩⟩⟩
/-- `c₃ = 0x20 · y₁ · y₂`. -/
instance : TowerStep GF2_32 := ⟨⟨0, ⟨0, ⟨0x20⟩⟩⟩⟩
/-- `c₄ = 0x20 · y₁ · y₂ · y₃`. -/
instance : TowerStep GF2_64 := ⟨⟨0, ⟨0, ⟨0, ⟨0x20⟩⟩⟩⟩⟩

/-- An element of GF(2¹²⁸) is 16 bytes. -/
theorem GF2_128.width : ByteCoords.width GF2_128 = 16 := rfl

/-- `a ∈ GF(2⁸)` as an element of GF(2¹²⁸): `a` in the lowest coordinate, zeros elsewhere. Share
indices become GF(2¹²⁸) points this way for the share tokens (`Encoding/Token.lean`). -/
def embed128 (a : GF256) : GF2_128 := ⟨⟨⟨⟨a, 0⟩, 0⟩, 0⟩, 0⟩

/-! ## Trace

`trace m x = x + x² + x⁴ + ⋯ + x^(2^(m-1))`. For a field with `2^m` elements this is the trace
over GF(2). `y² + y + c` has a root in that field only if `trace m c = 0` (proved in `proofs/`),
so `trace m c = 1` for each step's constant makes each step a field. -/

/-- `x + x² + x⁴ + ⋯` (`m` terms). -/
def trace {K : Type} [Zero K] [Add K] [Mul K] (m : Nat) (x : K) : K :=
  (go m x).1
where
  /-- Returns `(x + x² + ⋯ + x^(2^(n-1)), x^(2^n))`. -/
  go : Nat → K → K × K
    | 0, x => (0, x)
    | n + 1, x =>
      let r := go n x
      (r.1 + r.2, r.2 * r.2)

end QedShare
