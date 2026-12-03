import QedShare.Field.Laws

/-!
# Multiplicative inverse

The nonzero elements of GF(2⁸) form a group of order 255, so `a²⁵⁵ = 1` and `a⁻¹ = a²⁵⁴` for
`a ≠ 0`. We compute `a²⁵⁴` with a fixed chain of squarings and multiplications
(`254 = 2 + 4 + 8 + 16 + 32 + 64 + 128`), so the sequence of operations never depends on `a`.

In `qedshare`, `inv` is only applied to public share indices ([README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)), but
being constant-time costs nothing here. By this definition `inv 0 = 0`.
-/

namespace QedShare
namespace GF256

/-- Multiplicative inverse: `a²⁵⁴`, which is `a⁻¹` for `a ≠ 0` (and `0` for `a = 0`).
Uses 7 squarings and 6 multiplications in a fixed order. -/
def inv (a : GF256) : GF256 :=
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  let a16 := a8 * a8
  let a32 := a16 * a16
  let a64 := a32 * a32
  let a128 := a64 * a64
  a2 * a4 * a8 * a16 * a32 * a64 * a128

instance : Inv GF256 := ⟨inv⟩

/-- Division: `a / b = a * b⁻¹`. -/
instance : Div GF256 := ⟨fun a b => a * inv b⟩

/-- Every nonzero element times its inverse is one. -/
theorem mul_inv (a : GF256) (h : a ≠ 0) : a * inv a = 1 := by
  have h' : a.val ≠ 0 := fun hv => h (GF256.ext hv)
  clear h
  ext
  simp only [inv, val_mul, val_one, mulByte, xtime, mask]
  bv_decide

/-- The inverse of zero is zero (a convention; it is never used on zero). -/
theorem inv_zero : inv 0 = 0 := by decide

end GF256
end QedShare
