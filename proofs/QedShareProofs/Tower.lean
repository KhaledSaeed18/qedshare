import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import QedShareProofs.Field

/-!
# The tower GF(2¹⁶) … GF(2¹²⁸) is a field

The core defines `Quad K`, the elements `lo + hi·y` of `K[y] / (y² + y + c)`, with `+` and `×`
(`QedShare/Field/Tower.lean`). Here we prove:

1. **One step.** If `K` is a field of characteristic 2 and `y² + y + c` has no root in `K`, then
   `Quad K` is a field (`Quad.instField`). The inverse is `(lo + hi, hi) / N` with the norm
   `N = lo² + lo·hi + hi²·c`, which is nonzero exactly because there is no root.
2. **No root, from the trace.** If `K` has `2^m` elements and `r² + r = c`, then
   `trace m c = c + c² + ⋯ + c^(2^(m-1))` telescopes to `r^(2^m) + r = 0` (`trace_eq_zero_of_root`).
   So `trace m c = 1` rules out a root.
3. **The four steps.** Each constant has trace 1 (`decide`), so GF(2¹⁶), GF(2³²), GF(2⁶⁴) and
   GF(2¹²⁸) are fields, each with `2^(8·width)` elements.
4. **Scaling bytes is multiplication.** Multiplying every byte of `x` by `a ∈ GF(2⁸)` is the
   field product `embed a * x` (`scale_eq_embed_mul`). This is what lets the AMD proof treat a
   forger's byte-wise scaling as field multiplication.
-/

namespace QedShare

/-! ## GF(2⁸): characteristic 2 and 256 elements -/

namespace GF256

instance : CharP GF256 2 :=
  (CharP.charP_iff_prime_eq_zero (R := GF256) Nat.prime_two).mpr (by decide)

/-- GF(2⁸) as a finite type, through `UInt8 ≃ Fin 256`. -/
instance instFintype : Fintype GF256 :=
  Fintype.ofEquiv (Fin UInt8.size)
    { toFun := fun f => ⟨UInt8.ofFin f⟩
      invFun := fun g => g.val.toFin
      left_inv := fun f => UInt8.toFin_ofFin f
      right_inv := fun g => by ext; simp }

/-- GF(2⁸) has 256 elements. -/
theorem card : Fintype.card GF256 = 2 ^ 8 := by
  simp [Fintype.ofEquiv_card]

end GF256

/-! ## One quadratic step -/

namespace Quad

section Finite

variable {K : Type}

/-- `Quad K` is `K × K` as a finite type. -/
instance instFintype [Fintype K] : Fintype (Quad K) :=
  Fintype.ofEquiv (K × K)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun q => (q.lo, q.hi),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- `Quad K` has `|K|²` elements. -/
theorem card [Fintype K] : Fintype.card (Quad K) = Fintype.card K ^ 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_prod, sq]

end Finite

variable {K : Type} [Field K] [CharP K 2] [TowerStep K]

omit [TowerStep K] in
/-- In characteristic 2, `a + a = 0`. -/
theorem add_self' (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Negation is the identity in characteristic 2. -/
instance instNeg : Neg (Quad K) := ⟨id⟩

/-- Subtraction is addition in characteristic 2. -/
instance instSub : Sub (Quad K) := ⟨(· + ·)⟩

set_option linter.unusedSimpArgs false in
/-- `Quad K` is a commutative ring: the operations are the core ones, `-a = a`. -/
instance instCommRing : CommRing (Quad K) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  sub := Sub.sub
  npow := npowRec
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by show a + a = 0; ext <;> simp [add_self']
  sub_eq_add_neg _ _ := rfl
  left_distrib a b c := by
    ext <;> simp only [mul_lo, mul_hi, add_lo, add_hi] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_lo, mul_hi, add_lo, add_hi] <;> ring
  zero_mul a := by ext <;> simp [mul_lo, mul_hi]
  mul_zero a := by ext <;> simp [mul_lo, mul_hi]
  mul_assoc a b c := by
    ext <;> simp only [mul_lo, mul_hi, add_lo, add_hi] <;> ring_nf <;> reduce_mod_char!
  one_mul a := by
    ext
    · simp [mul_lo]
    · simp only [mul_hi, one_lo, one_hi, add_zero, one_mul]; ring_nf; reduce_mod_char!
  mul_one a := by
    ext
    · simp [mul_lo]
    · simp only [mul_hi, one_lo, one_hi, add_zero, mul_one]; ring_nf; reduce_mod_char!
  mul_comm a b := by ext <;> simp only [mul_lo, mul_hi] <;> ring_nf

/-- `Quad K` has characteristic 2. -/
instance instCharP : CharP (Quad K) 2 :=
  have : Nontrivial (Quad K) := ⟨⟨0, 1, fun h => by simpa using congrArg Quad.lo h⟩⟩
  (CharP.charP_iff_prime_eq_zero (R := Quad K) Nat.prime_two).mpr (by
    ext
    · show (0 : K) + 1 + 1 = 0; rw [zero_add, add_self']
    · show (0 : K) + 0 + 0 = 0; simp)

/-- The norm `N(lo + hi·y) = lo² + lo·hi + hi²·c` = `(lo + hi·y)(lo + hi + hi·y)`. -/
def norm (a : Quad K) : K := a.lo * a.lo + a.lo * a.hi + a.hi * a.hi * TowerStep.c

/-- `y² + y + c` has no root in `K`: the condition for `Quad K` to be a field. -/
def NoRoot (K : Type) [Field K] [TowerStep K] : Prop :=
  ∀ r : K, r * r + r + TowerStep.c ≠ 0

variable [hroot : Fact (NoRoot K)]

omit [CharP K 2] in
/-- The norm of a nonzero element is nonzero. -/
theorem norm_ne_zero (a : Quad K) (h : a ≠ 0) : norm a ≠ 0 := by
  intro hn
  by_cases hb : a.hi = 0
  · apply h
    have : a.lo * a.lo = 0 := by simpa [norm, hb] using hn
    ext
    · simpa using this
    · simpa using hb
  · apply hroot.out (a.lo / a.hi)
    have : (a.lo / a.hi) * (a.lo / a.hi) + a.lo / a.hi + TowerStep.c
        = norm a / (a.hi * a.hi) := by
      field_simp
      simp only [norm]; ring
    rw [this, hn, zero_div]

/-- `(lo + hi·y)⁻¹ = ((lo + hi) + hi·y) / N`, and `0⁻¹ = 0`. -/
instance instInv : Inv (Quad K) := ⟨fun a => ⟨(a.lo + a.hi) * (norm a)⁻¹, a.hi * (norm a)⁻¹⟩⟩

/-- `Quad K` is a field when `y² + y + c` has no root in `K`. -/
instance instField : Field (Quad K) where
  inv := Inv.inv
  div a b := a * b⁻¹
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel a h := by
    have hn := norm_ne_zero a h
    ext
    · show a.lo * ((a.lo + a.hi) * (norm a)⁻¹) + a.hi * (a.hi * (norm a)⁻¹) * TowerStep.c = 1
      rw [← mul_inv_cancel₀ hn]; simp only [norm]; ring
    · show (a.lo + a.hi) * ((a.lo + a.hi) * (norm a)⁻¹ + a.hi * (norm a)⁻¹)
          + a.lo * ((a.lo + a.hi) * (norm a)⁻¹) = 0
      ring_nf; reduce_mod_char!
  inv_zero := by
    ext
    · show (0 + 0) * (norm (0 : Quad K))⁻¹ = 0; simp
    · show 0 * (norm (0 : Quad K))⁻¹ = 0; simp
  exists_pair_ne := ⟨0, 1, fun h => by simpa using congrArg Quad.lo h⟩
  nnqsmul := _
  qsmul := _

end Quad

/-! ## No root from the trace -/

section Trace

variable {F : Type} [Field F] [CharP F 2]

/-- In characteristic 2, squaring is additive. -/
theorem sq_add_char2 (a b : F) : (a + b) * (a + b) = a * a + b * b := by
  ring_nf; reduce_mod_char!

/-- The trace loop on `r² + r`: after `n` steps, `(r^(2^n) + r, r^(2^(n+1)) + r^(2^n))`. -/
theorem trace_go_root (r : F) (n : Nat) :
    trace.go n (r * r + r) = (r ^ (2 ^ n) + r, r ^ (2 ^ (n + 1)) + r ^ (2 ^ n)) := by
  induction n with
  | zero => simp [trace.go, CharTwo.add_self_eq_zero, sq]
  | succ n ih =>
    simp only [trace.go, ih, sq_add_char2, Prod.mk.injEq]
    constructor
    · rw [pow_succ 2 n, pow_mul]; ring_nf; reduce_mod_char!
    · rw [← pow_add, ← pow_add, ← two_mul, ← two_mul, ← pow_succ', ← pow_succ']

/-- If `F` has `2^m` elements and `r² + r + c = 0`, then `trace m c = 0`. -/
theorem trace_eq_zero_of_root [Fintype F] {m : Nat} (hcard : Fintype.card F = 2 ^ m)
    (c r : F) (h : r * r + r + c = 0) : trace m c = 0 := by
  have hc : c = r * r + r := by
    have := congrArg (· + c) h
    simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
    exact this.symm
  rw [hc, trace, trace_go_root, ← hcard, FiniteField.pow_card, CharTwo.add_self_eq_zero]

/-- `trace m c = 1` in a field with `2^m` elements: `y² + y + c` has no root. -/
theorem noRoot_of_trace [Fintype F] [TowerStep F] {m : Nat} (hcard : Fintype.card F = 2 ^ m)
    (ht : trace m (TowerStep.c : F) = 1) : Quad.NoRoot F := by
  intro r h
  rw [trace_eq_zero_of_root hcard _ r h] at ht
  exact zero_ne_one ht

end Trace

/-! ## The four steps -/

instance : Fact (Quad.NoRoot GF256) :=
  ⟨noRoot_of_trace GF256.card (by decide +kernel)⟩

/-- GF(2¹⁶) has `2^16` elements. -/
theorem GF2_16.card : Fintype.card GF2_16 = 2 ^ 16 := by
  rw [Quad.card, GF256.card]; norm_num

instance : Fact (Quad.NoRoot GF2_16) :=
  ⟨noRoot_of_trace GF2_16.card (by decide +kernel)⟩

/-- GF(2³²) has `2^32` elements. -/
theorem GF2_32.card : Fintype.card GF2_32 = 2 ^ 32 := by
  rw [Quad.card, GF2_16.card]; norm_num

instance : Fact (Quad.NoRoot GF2_32) :=
  ⟨noRoot_of_trace GF2_32.card (by decide +kernel)⟩

/-- GF(2⁶⁴) has `2^64` elements. -/
theorem GF2_64.card : Fintype.card GF2_64 = 2 ^ 64 := by
  rw [Quad.card, GF2_32.card]; norm_num

instance : Fact (Quad.NoRoot GF2_64) :=
  ⟨noRoot_of_trace GF2_64.card (by decide +kernel)⟩

/-- GF(2¹²⁸) has `2^128` elements. -/
theorem GF2_128.card : Fintype.card GF2_128 = 2 ^ 128 := by
  rw [Quad.card, GF2_64.card]; norm_num

/-- **GF(2¹²⁸) is a field** (the tower's last step). -/
theorem GF2_128.isField : IsField GF2_128 := Field.toIsField GF2_128

/-! ## Scaling every byte is multiplication by an embedded byte -/

namespace Quad

variable {K : Type} [Field K] [CharP K 2] [TowerStep K] [ByteCoords K]

/-- One step: if scaling the bytes of `K` by `a` is multiplication by `e`, then scaling the bytes
of `Quad K` by `a` is multiplication by `⟨e, 0⟩`. -/
theorem scale_eq_mul {a : GF256} {e : K} (h : ∀ x : K, ByteCoords.scale a x = e * x)
    (q : Quad K) : ByteCoords.scale a q = (⟨e, 0⟩ : Quad K) * q := by
  ext
  · show ByteCoords.scale a q.lo = e * q.lo + 0 * q.hi * TowerStep.c
    simp [h]
  · show ByteCoords.scale a q.hi = (e + 0) * (q.lo + q.hi) + e * q.lo
    rw [h]; ring_nf; reduce_mod_char!

end Quad

/-- `a ∈ GF(2⁸)` as an element of GF(2¹²⁸): `a` in the lowest coordinate, zeros elsewhere. -/
def embed128 (a : GF256) : GF2_128 := ⟨⟨⟨⟨a, 0⟩, 0⟩, 0⟩, 0⟩

/-- **Scaling every byte of `x` by `a` is the field product `embed128 a * x`.** -/
theorem scale_eq_embed_mul (a : GF256) (x : GF2_128) :
    ByteCoords.scale a x = embed128 a * x :=
  Quad.scale_eq_mul (Quad.scale_eq_mul (Quad.scale_eq_mul (Quad.scale_eq_mul
    (fun _ => rfl)))) x

end QedShare
