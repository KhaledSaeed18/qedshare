import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Defs
import QedShare

/-!
# `GF256` is a Mathlib field

This connects our `GF256` to Mathlib's algebra hierarchy, so that Mathlib's polynomial and
Lagrange-interpolation theorems apply to it. Every operation is the core one (`+` is XOR, `*` is
the constant-time multiply), and every axiom is a theorem already proved in the core package.
Nothing is redefined (ADR 0004).
-/

namespace QedShare.GF256

instance instCommRing : CommRing GF256 where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  sub := Sub.sub
  npow := npowRec
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => add_self a
  sub_eq_add_neg := fun _ _ => rfl
  add_comm := add_comm
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm

instance instField : Field GF256 where
  inv := inv
  div := (· / ·)
  div_eq_mul_inv := fun _ _ => rfl
  mul_inv_cancel := fun a h => mul_inv a h
  inv_zero := inv_zero
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

end QedShare.GF256
