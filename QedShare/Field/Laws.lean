import QedShare.Field.Mul

/-!
# Field laws for multiplication

All laws are proved first for the textbook `mulSpecByte` / constant-time `mulByte` on bytes with
`bv_decide`, then lifted to `GF256`.

`bv_decide` turns a goal about fixed-width bit vectors into a SAT problem and asks a SAT solver
(CaDiCaL) for a proof. The solver's LRAT certificate is checked by compiled code, and each
`bv_decide` call adds one auxiliary axiom (`<theorem>._native.bv_decide.ax_…`) recording that the
checker accepted it (see [README: What you have to trust](https://github.com/KhaledSaeed18/qedshare#what-you-have-to-trust)).
-/

namespace QedShare
namespace GF256

/-- Multiplication is commutative. -/
theorem mul_comm (a b : GF256) : a * b = b * a := by
  ext
  simp only [val_mul, mulByte, xtime, mask]
  bv_decide

/-- One is a right identity for multiplication. -/
theorem mul_one (a : GF256) : a * 1 = a := by
  ext
  simp only [val_mul, val_one, mulByte, xtime, mask]
  bv_decide

/-- One is a left identity for multiplication. -/
theorem one_mul (a : GF256) : 1 * a = a := by
  rw [mul_comm]; exact mul_one a

/-- Multiplying by zero gives zero. -/
theorem mul_zero (a : GF256) : a * 0 = 0 := by
  ext
  simp only [val_mul, val_zero, mulByte, xtime, mask]
  bv_decide

/-- Zero times anything is zero. -/
theorem zero_mul (a : GF256) : 0 * a = 0 := by
  rw [mul_comm]; exact mul_zero a

/-- Multiplication distributes over addition (left). -/
theorem mul_add (a b c : GF256) : a * (b + c) = a * b + a * c := by
  ext
  simp only [val_mul, val_add, mulByte, xtime, mask]
  bv_decide

/-- Multiplication distributes over addition (right). -/
theorem add_mul (a b c : GF256) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

/-! ## Associativity

A direct `bv_decide` proof of associativity times out: it has 24 input bits and the circuit is
mostly XORs, which SAT solvers handle badly.
Instead, split `a` into its 8 bits (`a = Σᵢ bitPart a i`). Multiplication is linear in its left
argument, so associativity for `a` follows from associativity for each single bit, and each of
those is a much easier SAT problem (one free bit of `a`, plus `b` and `c`).
-/

/-- Bit `i` of `a`, kept in place: `a &&& 2ⁱ`. -/
def bitPart (a : UInt8) (i : UInt8) : UInt8 := a &&& ((1 : UInt8) <<< i)

/-- Every byte is the XOR of its 8 bits. -/
theorem decomp (a : UInt8) : a = bitPart a 0 ^^^ bitPart a 1 ^^^ bitPart a 2 ^^^ bitPart a 3 ^^^
    bitPart a 4 ^^^ bitPart a 5 ^^^ bitPart a 6 ^^^ bitPart a 7 := by
  simp only [bitPart]; bv_decide

/-- Byte multiplication is linear in its left argument (over XOR). -/
theorem mulByte_xor_left (a a' b : UInt8) :
    mulByte (a ^^^ a') b = mulByte a b ^^^ mulByte a' b := by
  simp only [mulByte, xtime, mask]; bv_decide

/-- Associativity when the left factor has at most one bit set (bit `i`). -/
theorem assoc_bit (i : UInt8) (hi : i < 8) (a b c : UInt8) :
    mulByte (mulByte (bitPart a i) b) c = mulByte (bitPart a i) (mulByte b c) := by
  simp only [bitPart, mulByte, xtime, mask]
  bv_decide (config := { timeout := 600 })

/-- Multiplication is associative. -/
theorem mul_assoc (a b c : GF256) : a * b * c = a * (b * c) := by
  ext
  simp only [val_mul]
  rw [decomp a.val]
  simp only [mulByte_xor_left, assoc_bit 0 (by decide), assoc_bit 1 (by decide),
    assoc_bit 2 (by decide), assoc_bit 3 (by decide), assoc_bit 4 (by decide),
    assoc_bit 5 (by decide), assoc_bit 6 (by decide), assoc_bit 7 (by decide)]

end GF256
end QedShare
