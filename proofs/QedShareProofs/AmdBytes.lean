import QedShareProofs.AmdField

/-!
# From bytes to the field, for the AMD proof

The AMD tag works on 16-byte blocks read as GF(2¹²⁸) elements, while a forger changes bytes.
This file connects the two:

* `ofBytes_lin`: reading `a·u + v` (byte by byte) gives `a·(read u) + read v`, at every tower level.
* `toBytes_ofBytes`: 16 bytes read and written back are unchanged.
* `ofBytes_eq_zero`: if at most 16 bytes read as `0`, they are all `0`.
* `embed128`: GF(2⁸) sits inside GF(2¹²⁸) as a ring (`embed128_mul`, `embed128_pow`), injectively.
* `pow_eq_one_of_gcd`: in GF(2⁸)*, `a^n = 1` with `gcd(n, 255) = 1` forces `a = 1`.
* `powAcc_eq`, `hornerX_eq`: the core's loops compute `x^n` and `Σᵢ bᵢ·x^(i+1)`.
-/

namespace QedShare

open Finset

/-! ## Byte lemmas, one tower step at a time -/

namespace Quad

variable {K : Type} [ByteCoords K]

/-- Step for `ofBytes_lin`. -/
theorem ofBytes_lin_step [Add K] (a : GF256)
    (hK : ∀ u v : List GF256, u.length = v.length →
      (ByteCoords.ofBytes (List.zipWith (fun p q => a * p + q) u v) : K)
        = ByteCoords.scale a (ByteCoords.ofBytes u) + ByteCoords.ofBytes v)
    (u v : List GF256) (h : u.length = v.length) :
    (ByteCoords.ofBytes (List.zipWith (fun p q => a * p + q) u v) : Quad K)
      = ByteCoords.scale a (ByteCoords.ofBytes u) + ByteCoords.ofBytes v := by
  ext
  · show ByteCoords.ofBytes (List.take _ (List.zipWith _ u v)) = _
    rw [List.take_zipWith, hK _ _ (by simp [h])]; rfl
  · show ByteCoords.ofBytes (List.drop _ (List.zipWith _ u v)) = _
    rw [List.drop_zipWith, hK _ _ (by simp [h])]; rfl

/-- Step for `toBytes_ofBytes`. -/
theorem toBytes_ofBytes_step
    (hK : ∀ l : List GF256, l.length = ByteCoords.width K →
      ByteCoords.toBytes (ByteCoords.ofBytes l : K) = l)
    (l : List GF256) (h : l.length = ByteCoords.width (Quad K)) :
    ByteCoords.toBytes (ByteCoords.ofBytes l : Quad K) = l := by
  have hw : ByteCoords.width (Quad K) = 2 * ByteCoords.width K := rfl
  show ByteCoords.toBytes (ByteCoords.ofBytes (l.take (ByteCoords.width K)) : K)
      ++ ByteCoords.toBytes (ByteCoords.ofBytes (l.drop (ByteCoords.width K)) : K) = l
  rw [hK _ (by simp; omega), hK _ (by simp; omega), List.take_append_drop]

/-- Step for `ofBytes_eq_zero`. -/
theorem ofBytes_eq_zero_step [Zero K]
    (hK : ∀ l : List GF256, l.length ≤ ByteCoords.width K →
      (ByteCoords.ofBytes l : K) = 0 → ∀ b ∈ l, b = 0)
    (l : List GF256) (h : l.length ≤ ByteCoords.width (Quad K))
    (h0 : (ByteCoords.ofBytes l : Quad K) = 0) : ∀ b ∈ l, b = 0 := by
  have hw : ByteCoords.width (Quad K) = 2 * ByteCoords.width K := rfl
  have h1 : (ByteCoords.ofBytes (l.take (ByteCoords.width K)) : K) = 0 := congrArg Quad.lo h0
  have h2 : (ByteCoords.ofBytes (l.drop (ByteCoords.width K)) : K) = 0 := congrArg Quad.hi h0
  intro b hb
  rw [← List.take_append_drop (ByteCoords.width K) l, List.mem_append] at hb
  rcases hb with hb | hb
  · exact hK _ (by simp) h1 b hb
  · exact hK _ (by simp; omega) h2 b hb

end Quad

namespace GF256

/-- Base case of `ofBytes_lin`. -/
theorem ofBytes_lin (a : GF256) (u v : List GF256) (h : u.length = v.length) :
    (ByteCoords.ofBytes (List.zipWith (fun p q => a * p + q) u v) : GF256)
      = ByteCoords.scale a (ByteCoords.ofBytes u) + ByteCoords.ofBytes v := by
  cases u <;> cases v <;> simp_all [ByteCoords.ofBytes, ByteCoords.scale]

/-- Base case of `toBytes_ofBytes`. -/
theorem toBytes_ofBytes (l : List GF256) (h : l.length = ByteCoords.width GF256) :
    ByteCoords.toBytes (ByteCoords.ofBytes l : GF256) = l := by
  match l, h with
  | [b], _ => rfl

/-- Base case of `ofBytes_eq_zero`. -/
theorem ofBytes_eq_zero (l : List GF256) (h : l.length ≤ ByteCoords.width GF256)
    (h0 : (ByteCoords.ofBytes l : GF256) = 0) : ∀ b ∈ l, b = 0 := by
  match l, h with
  | [], _ => simp
  | [b], _ => simpa [ByteCoords.ofBytes] using h0

end GF256

/-- Reading `a·u + v` byte by byte gives `a·(read u) + read v` in GF(2¹²⁸). -/
theorem ofBytes_lin (a : GF256) (u v : List GF256) (h : u.length = v.length) :
    (ByteCoords.ofBytes (List.zipWith (fun p q => a * p + q) u v) : GF2_128)
      = embed128 a * ByteCoords.ofBytes u + ByteCoords.ofBytes v := by
  rw [← scale_eq_embed_mul]
  exact Quad.ofBytes_lin_step a (Quad.ofBytes_lin_step a (Quad.ofBytes_lin_step a
    (Quad.ofBytes_lin_step a (GF256.ofBytes_lin a)))) u v h

/-- 16 bytes read as GF(2¹²⁸) and written back are unchanged. -/
theorem toBytes_ofBytes (l : List GF256) (h : l.length = 16) :
    ByteCoords.toBytes (ByteCoords.ofBytes l : GF2_128) = l :=
  Quad.toBytes_ofBytes_step (Quad.toBytes_ofBytes_step (Quad.toBytes_ofBytes_step
    (Quad.toBytes_ofBytes_step GF256.toBytes_ofBytes))) l h

/-- At most 16 bytes that read as `0` in GF(2¹²⁸) are all `0`. -/
theorem ofBytes_eq_zero (l : List GF256) (h : l.length ≤ 16)
    (h0 : (ByteCoords.ofBytes l : GF2_128) = 0) : ∀ b ∈ l, b = 0 :=
  Quad.ofBytes_eq_zero_step (Quad.ofBytes_eq_zero_step (Quad.ofBytes_eq_zero_step
    (Quad.ofBytes_eq_zero_step GF256.ofBytes_eq_zero))) l h h0

/-! ## GF(2⁸) inside GF(2¹²⁸) -/

/-- `embed128` respects multiplication. -/
theorem embed128_mul (a b : GF256) : embed128 (a * b) = embed128 a * embed128 b := by
  rw [← scale_eq_embed_mul]
  simp [embed128, ByteCoords.scale]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- `embed128 1 = 1`. -/
theorem embed128_one : embed128 1 = 1 := rfl

/-- `embed128` respects powers. -/
theorem embed128_pow (a : GF256) (n : ℕ) : embed128 (a ^ n) = embed128 a ^ n := by
  induction n with
  | zero => simp [embed128_one]
  | succ n ih => rw [pow_succ, embed128_mul, ih, pow_succ]

/-- `embed128` is injective. -/
theorem embed128_injective : Function.Injective embed128 := fun _ _ h =>
  congrArg (fun q : GF2_128 => q.lo.lo.lo.lo) h

/-- In GF(2⁸)*, `a^n = 1` with `gcd(n, 255) = 1` forces `a = 1` (the order of `a` divides
both `n` and 255). -/
theorem pow_eq_one_of_gcd (a : GF256) (ha : a ≠ 0) (n : ℕ) (hg : Nat.gcd n 255 = 1)
    (h : a ^ n = 1) : a = 1 := by
  have h255 : a ^ 255 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a ha
    rwa [GF256.card] at this
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one h255)
  rw [hg, Nat.dvd_one] at hd
  exact orderOf_eq_one_iff.mp hd

/-! ## The core's loops in the field -/

namespace Amd

/-- `powAcc x n acc = acc · xⁿ`. -/
theorem powAcc_eq (x : GF2_128) (n : ℕ) (acc : GF2_128) : powAcc x n acc = acc * x ^ n := by
  induction n generalizing acc with
  | zero => simp [powAcc]
  | succ n ih => rw [powAcc, ih, pow_succ', mul_assoc]

/-- The Horner loop over the reversed blocks is `Σᵢ bᵢ·xⁱ`. -/
theorem foldl_reverse_eq (x : GF2_128) (bs : List GF2_128) :
    bs.reverse.foldl (fun acc b => b + x * acc) 0
      = ∑ i ∈ range bs.length, bs.getD i 0 * x ^ i := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.foldl_cons, List.foldl_nil, List.getD_cons_succ, List.getD_cons_zero,
      pow_zero, mul_one, Finset.mul_sum, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

/-- `hornerX x bs = Σᵢ bᵢ·x^(i+1)`. -/
theorem hornerX_eq (x : GF2_128) (bs : List GF2_128) :
    hornerX x bs = ∑ i ∈ range bs.length, bs.getD i 0 * x ^ (i + 1) := by
  rw [hornerX, foldl_reverse_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The tag in field terms: `t = x^(D+2) + Σᵢ bᵢ·x^(i+1)`. -/
theorem tag_eq (s : List GF256) (x : GF2_128) :
    tag s x = x ^ (chooseD (blocks s).length + 2)
      + ∑ i ∈ range (blocks s).length, (blocks s).getD i 0 * x ^ (i + 1) := by
  rw [tag, powAcc_eq, one_mul, hornerX_eq]

end Amd
end QedShare
