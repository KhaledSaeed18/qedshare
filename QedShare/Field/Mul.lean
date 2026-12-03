import QedShare.Field.GF256

/-!
# Multiplication in GF(2⁸)

Two versions:

* `mulSpec`: the textbook definition from FIPS 197 §4.2. It is easy to check by eye, but it
  branches on the bits of its inputs, so it must never run on secret data.
* `mul`: the version used at runtime. It does the same computation with **no branches and no
  table lookups**: each `if` is replaced by a mask that is `0x00` or `0xFF`.

`mul_eq_mulSpec` proves the two agree on all 65 536 input pairs.
-/

namespace QedShare
namespace GF256

/-! ## Textbook specification -/

/-- Multiply a byte by `x` (i.e. by `0x02`) modulo `0x11B`, the textbook way (FIPS 197 §4.2.1):
shift left, and if a bit fell off the top, XOR in `0x1B`. Branches on its input. -/
def xtimeSpec (a : UInt8) : UInt8 :=
  if a &&& 0x80 = 0 then a <<< 1 else (a <<< 1) ^^^ 0x1B

/-- `bitSet b i` is true when bit `i` of `b` is 1. -/
def bitSet (b : UInt8) (i : UInt8) : Bool := (b >>> i) &&& 1 = 1

/-- Textbook GF(2⁸) multiplication of bytes: `a · b = Σ_{i : bit i of b is 1} a · xⁱ`.
`aᵢ` below is `a · xⁱ`. Branches on `b`; specification only. -/
def mulSpecByte (a b : UInt8) : UInt8 :=
  let a0 := a
  let a1 := xtimeSpec a0
  let a2 := xtimeSpec a1
  let a3 := xtimeSpec a2
  let a4 := xtimeSpec a3
  let a5 := xtimeSpec a4
  let a6 := xtimeSpec a5
  let a7 := xtimeSpec a6
  (if bitSet b 0 then a0 else 0) ^^^ (if bitSet b 1 then a1 else 0) ^^^
  (if bitSet b 2 then a2 else 0) ^^^ (if bitSet b 3 then a3 else 0) ^^^
  (if bitSet b 4 then a4 else 0) ^^^ (if bitSet b 5 then a5 else 0) ^^^
  (if bitSet b 6 then a6 else 0) ^^^ (if bitSet b 7 then a7 else 0)

/-- Textbook GF(2⁸) multiplication (specification only, not constant-time). -/
def mulSpec (a b : GF256) : GF256 := ⟨mulSpecByte a.val b.val⟩

/-! ## Constant-time implementation -/

/-- `mask b` is `0xFF` if the lowest bit of `b` is 1 and `0x00` otherwise, without branching
(`0 - 1 = 0xFF` in 8-bit arithmetic). -/
@[inline] def mask (b : UInt8) : UInt8 := (0 : UInt8) - (b &&& 1)

/-- Constant-time multiply by `x` modulo `0x11B`: like `xtimeSpec`, but the conditional XOR of
`0x1B` is done with a mask built from the top bit. -/
@[inline] def xtime (a : UInt8) : UInt8 := (a <<< 1) ^^^ ((0x1B : UInt8) &&& mask (a >>> 7))

/-- Constant-time GF(2⁸) multiplication of bytes: the same sum as `mulSpecByte`, with every
`if bit then aᵢ else 0` replaced by `aᵢ &&& mask (b >>> i)`. No branches, no tables. -/
def mulByte (a b : UInt8) : UInt8 :=
  let a0 := a
  let a1 := xtime a0
  let a2 := xtime a1
  let a3 := xtime a2
  let a4 := xtime a3
  let a5 := xtime a4
  let a6 := xtime a5
  let a7 := xtime a6
  (a0 &&& mask b) ^^^ (a1 &&& mask (b >>> 1)) ^^^
  (a2 &&& mask (b >>> 2)) ^^^ (a3 &&& mask (b >>> 3)) ^^^
  (a4 &&& mask (b >>> 4)) ^^^ (a5 &&& mask (b >>> 5)) ^^^
  (a6 &&& mask (b >>> 6)) ^^^ (a7 &&& mask (b >>> 7))

/-- GF(2⁸) multiplication, constant-time. This is the `*` used everywhere at runtime. -/
def mul (a b : GF256) : GF256 := ⟨mulByte a.val b.val⟩

instance : Mul GF256 := ⟨mul⟩

/-- The byte of a product is the constant-time byte multiply `mulByte`. -/
@[simp] theorem val_mul (a b : GF256) : (a * b).val = mulByte a.val b.val := rfl

/-- The constant-time byte multiply equals the textbook byte multiply, for every input. -/
theorem mulByte_eq_mulSpecByte (a b : UInt8) : mulByte a b = mulSpecByte a b := by
  simp only [mulByte, mulSpecByte, xtime, xtimeSpec, mask, bitSet]
  bv_decide

/-- The constant-time multiply equals the textbook multiply, for every input. -/
theorem mul_eq_mulSpec (a b : GF256) : a * b = mulSpec a b := by
  ext; simp only [val_mul, mulSpec]; exact mulByte_eq_mulSpecByte a.val b.val

end GF256
end QedShare
