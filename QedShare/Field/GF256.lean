import Std.Tactic.BVDecide

/-!
# The field GF(2⁸): elements and addition

An element of GF(2⁸) is a byte, read as a polynomial of degree < 8 over GF(2): bit `i` is the
coefficient of `xⁱ`. Addition (and subtraction) is XOR.

`GF256` is a *structure* wrapping `UInt8`, not an `abbrev`. That way `+` and `*` on
`GF256` can only ever mean field operations, never byte arithmetic mod 256. Lean represents a
one-field structure as the bare field at runtime, so this costs nothing.
-/

namespace QedShare

/-- An element of GF(2⁸) with the AES reduction polynomial `x⁸ + x⁴ + x³ + x + 1` (`0x11B`). -/
structure GF256 where
  /-- The underlying byte. Bit `i` is the coefficient of `xⁱ`. -/
  val : UInt8
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace GF256

/-- Two field elements are equal when their bytes are equal. -/
@[ext] theorem ext {a b : GF256} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- The additive identity, the zero polynomial. -/
def zero : GF256 := ⟨0⟩

/-- The multiplicative identity, the constant polynomial `1`. -/
def one : GF256 := ⟨1⟩

/-- Field addition: coefficient-wise addition mod 2, i.e. XOR of the bytes. -/
def add (a b : GF256) : GF256 := ⟨a.val ^^^ b.val⟩

instance : Zero GF256 := ⟨zero⟩
instance : One GF256 := ⟨one⟩
instance : Add GF256 := ⟨add⟩

/-- Subtraction equals addition in characteristic 2. -/
instance : Sub GF256 := ⟨add⟩

/-- Negation is the identity in characteristic 2. -/
instance : Neg GF256 := ⟨id⟩

/-- The byte of `0` is `0`. -/
@[simp] theorem val_zero : (0 : GF256).val = 0 := rfl
/-- The byte of `1` is `1`. -/
@[simp] theorem val_one : (1 : GF256).val = 1 := rfl
/-- Addition is XOR of the bytes. -/
@[simp] theorem val_add (a b : GF256) : (a + b).val = a.val ^^^ b.val := rfl
/-- Subtraction is also XOR of the bytes. -/
@[simp] theorem val_sub (a b : GF256) : (a - b).val = a.val ^^^ b.val := rfl
/-- Every element is its own negative (characteristic 2). -/
@[simp] theorem neg_eq (a : GF256) : -a = a := rfl

/-- Subtraction is addition. -/
theorem sub_eq_add (a b : GF256) : a - b = a + b := rfl

/-- Addition is commutative. -/
theorem add_comm (a b : GF256) : a + b = b + a := by
  ext; simp only [val_add]; bv_decide

/-- Addition is associative. -/
theorem add_assoc (a b c : GF256) : a + b + c = a + (b + c) := by
  ext; simp only [val_add]; bv_decide

/-- Zero is a right identity for addition. -/
theorem add_zero (a : GF256) : a + 0 = a := by
  ext; simp only [val_add, val_zero]; bv_decide

/-- Zero is a left identity for addition. -/
theorem zero_add (a : GF256) : 0 + a = a := by
  ext; simp only [val_add, val_zero]; bv_decide

/-- Every element is its own additive inverse: `a + a = 0`. -/
theorem add_self (a : GF256) : a + a = 0 := by
  ext; simp only [val_add, val_zero]; bv_decide

end GF256
end QedShare
