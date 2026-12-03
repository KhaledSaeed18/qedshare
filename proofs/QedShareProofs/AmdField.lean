import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import QedShareProofs.Tower

/-!
# The AMD bound in a field

Field-level core of the AMD proof. Let `F` be a finite field of characteristic 2 and
`t(x) = x^(D+2) + b₁·x + ⋯ + b_d·x^d` (the tag of the blocks `b`, `d ≤ D`, `D` odd).
A forger turns `(b, x, t)` into `(A·bᵢ + δᵢ, A·x + δx, A·t + δt)` with `A ≠ 0`, where `A^(D+1) = 1`
only for `A = 1`. The forged triple passes the check exactly when `x` is a root of

```
P(X) = (A·X + δx)^(D+2) + Σᵢ (A·bᵢ + δᵢ)·(A·X + δx)^i − A·(X^(D+2) + Σᵢ bᵢ·Xⁱ) − δt.
```

`checkPoly_ne_zero`: unless the change is the identity, `P ≠ 0`:
* `A ≠ 1`: the `X^(D+2)` coefficient is `A^(D+2) − A = A·(A^(D+1) − 1) ≠ 0`;
* `A = 1`, `δx ≠ 0`: the `X^(D+1)` coefficient is `(D + 2)·δx = δx` (`D + 2` is odd);
* `A = 1`, `δx = 0`: `P = Σᵢ δᵢ·Xⁱ − δt`.

`P` has degree `≤ D + 2`, so at most `D + 2` keys pass (`card_pass_le`).
-/

namespace QedShare
namespace Amd

open Polynomial Finset

variable {F : Type} [Field F]

/-- `Σᵢ bᵢ·X^(i+1)` (block `i` of the list is the coefficient of `X^(i+1)`). -/
noncomputable def sumP (bs : List F) : F[X] :=
  ∑ i ∈ range bs.length, C (bs.getD i 0) * X ^ (i + 1)

/-- The check polynomial: its roots are the keys for which the forged triple passes. -/
noncomputable def checkPoly (D : ℕ) (A δx δt : F) (bs δs : List F) : F[X] :=
  (C A * X + C δx) ^ (D + 2)
    + ∑ i ∈ range bs.length, C (A * bs.getD i 0 + δs.getD i 0) * (C A * X + C δx) ^ (i + 1)
    - C A * (X ^ (D + 2) + sumP bs) - C δt

/-- Evaluating `sumP`. -/
theorem eval_sumP (bs : List F) (x : F) :
    (sumP bs).eval x = ∑ i ∈ range bs.length, bs.getD i 0 * x ^ (i + 1) := by
  simp [sumP, eval_finsetSum]

/-- Evaluating the check polynomial. -/
theorem eval_checkPoly (D : ℕ) (A δx δt : F) (bs δs : List F) (x : F) :
    (checkPoly D A δx δt bs δs).eval x
      = (A * x + δx) ^ (D + 2)
        + ∑ i ∈ range bs.length, (A * bs.getD i 0 + δs.getD i 0) * (A * x + δx) ^ (i + 1)
        - A * (x ^ (D + 2) + ∑ i ∈ range bs.length, bs.getD i 0 * x ^ (i + 1)) - δt := by
  simp [checkPoly, eval_finsetSum, eval_sumP]

/-- `(C A * X + C δx)^n` has degree at most `n`. -/
theorem natDegree_lin_pow (A δx : F) (n : ℕ) : ((C A * X + C δx) ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natDegree_linear_le (a := A) (b := δx))

/-- Coefficient `m` of the sum part vanishes once `m > len`. -/
theorem coeff_sum_lin_eq_zero (A δx : F) (bs δs : List F) (m : ℕ) (hm : bs.length < m) :
    (∑ i ∈ range bs.length, C (A * bs.getD i 0 + δs.getD i 0) * (C A * X + C δx) ^ (i + 1)).coeff m
      = 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
  have := natDegree_lin_pow A δx (i + 1)
  have := Finset.mem_range.mp hi
  omega

/-- Coefficient `m` of `sumP` vanishes once `m > len`. -/
theorem coeff_sumP_eq_zero (bs : List F) (m : ℕ) (hm : bs.length < m) : (sumP bs).coeff m = 0 := by
  rw [sumP, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_C_mul_X_pow]
  have := Finset.mem_range.mp hi
  rw [ite_eq_right (by omega)]

/-- Coefficient `j + 1` of `sumP` is block `j`. -/
theorem coeff_sumP_succ (bs : List F) (j : ℕ) (hj : j < bs.length) :
    (sumP bs).coeff (j + 1) = bs.getD j 0 := by
  rw [sumP, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hij; rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- Coefficient `0` of `sumP` is `0`. -/
theorem coeff_sumP_zero (bs : List F) : (sumP bs).coeff 0 = 0 := by
  rw [sumP, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- In characteristic 2, an odd number is `1`. -/
theorem cast_odd [CharP F 2] (n : ℕ) (h : n % 2 = 1) : (n : F) = 1 := by
  rw [← Nat.div_add_mod n 2, h]; push_cast; rw [CharTwo.two_eq_zero, zero_mul, zero_add]

/-- The check polynomial has degree at most `D + 2` (when `len ≤ D`). -/
theorem natDegree_checkPoly (D : ℕ) (A δx δt : F) (bs δs : List F) (hD : bs.length ≤ D) :
    (checkPoly D A δx δt bs δs).natDegree ≤ D + 2 := by
  have hsum : (∑ i ∈ range bs.length,
      C (A * bs.getD i 0 + δs.getD i 0) * (C A * X + C δx) ^ (i + 1)).natDegree ≤ D + 2 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_lin_pow A δx _).trans ?_)
    have := Finset.mem_range.mp hi; omega
  have hsP : (sumP bs).natDegree ≤ D + 2 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hi; omega
  have h3 : (C A * (X ^ (D + 2) + sumP bs)).natDegree ≤ D + 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (natDegree_X_pow_le _) hsP)
  unfold checkPoly
  refine (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
    (natDegree_lin_pow A δx _) hsum) h3) (natDegree_C δt).le).trans ?_
  simp

/-- **The check polynomial is nonzero** unless the change is the identity. -/
theorem checkPoly_ne_zero [CharP F 2] (D : ℕ) (A δx δt : F) (bs δs : List F) (hD : bs.length ≤ D)
    (hodd : D % 2 = 1) (hA0 : A ≠ 0) (hA : A ^ (D + 1) = 1 → A = 1)
    (hne : ¬ (A = 1 ∧ δx = 0 ∧ (∀ i < bs.length, δs.getD i 0 = 0) ∧ δt = 0)) :
    checkPoly D A δx δt bs δs ≠ 0 := by
  intro hP
  by_cases h1 : A = 1
  · subst h1
    by_cases hx : δx = 0
    · subst hx
      -- P = Σ δᵢ Xⁱ⁺¹ − δt.
      have hδ : ∀ j < bs.length, δs.getD j 0 = 0 := by
        intro j hj
        have := congrArg (fun r : F[X] => r.coeff (j + 1)) hP
        simp only [checkPoly, map_one, one_mul, map_zero, add_zero, coeff_sub, coeff_add,
          coeff_X_pow, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_zero] at this
        rw [Finset.sum_eq_single j] at this
        · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), coeff_sumP_succ bs j hj] at this
          simpa using this
        · intro i _ hij; rw [ite_eq_right (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      have ht : δt = 0 := by
        have := congrArg (fun r : F[X] => r.coeff 0) hP
        simp only [checkPoly, map_one, one_mul, map_zero, add_zero, coeff_sub, coeff_add,
          coeff_X_pow, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_zero, coeff_sumP_zero] at this
        simpa [ite_eq_right (by omega : (0 : ℕ) ≠ D + 2)] using this
      exact hne ⟨rfl, rfl, hδ, ht⟩
    · -- Coefficient D + 1 is (D + 2)·δx = δx.
      have := congrArg (fun r : F[X] => r.coeff (D + 1)) hP
      simp only [checkPoly, coeff_sub, coeff_add] at this
      have e1 : ((C 1 * X + C δx) ^ (D + 2)).coeff (D + 1) = δx := by
        rw [map_one, one_mul, coeff_X_add_C_pow, show D + 2 - (D + 1) = 1 by omega,
          Nat.choose_succ_self_right, cast_odd (D + 2) (by omega), pow_one, mul_one]
      have e2 := coeff_sum_lin_eq_zero 1 δx bs δs (D + 1) (by omega)
      have e3 : (C 1 * (X ^ (D + 2) + sumP bs)).coeff (D + 1) = 0 := by
        rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_sumP_eq_zero bs _ (by omega),
          ite_eq_right (by omega)]
        simp
      have e4 : (C δt).coeff (D + 1) = 0 := by rw [coeff_C, ite_eq_right (by omega)]
      rw [e1, e2, e3, e4] at this
      exact hx (by simpa using this)
  · -- Coefficient D + 2 is A^(D+2) − A.
    have := congrArg (fun r : F[X] => r.coeff (D + 2)) hP
    have hlead : ((C A * X + C δx) ^ (D + 2)).coeff (D + 2) = A ^ (D + 2) := by
      have := coeff_pow_of_natDegree_le (m := D + 2) (natDegree_linear_le (a := A) (b := δx))
      simpa using this
    simp only [checkPoly, coeff_sub, coeff_add] at this
    have e2 := coeff_sum_lin_eq_zero A δx bs δs (D + 2) (by omega)
    have e3 : (C A * (X ^ (D + 2) + sumP bs)).coeff (D + 2) = A := by
      rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_sumP_eq_zero bs _ (by omega),
        ite_eq_left rfl]
      simp
    have e4 : (C δt).coeff (D + 2) = 0 := by rw [coeff_C, ite_eq_right (by omega)]
    rw [hlead, e2, e3, e4] at this
    have hpow : A ^ (D + 1) = 1 := by
      have h' : A * A ^ (D + 1) = A * 1 := by
        rw [← pow_succ', mul_one]; simpa [sub_eq_zero] using this
      exact mul_left_cancel₀ hA0 h'
    exact h1 (hA hpow)

/-- **At most `D + 2` keys pass** a change that is not the identity. -/
theorem card_pass_le [CharP F 2] [Fintype F] [DecidableEq F] (D : ℕ) (A δx δt : F) (bs δs : List F)
    (hD : bs.length ≤ D) (hodd : D % 2 = 1) (hA0 : A ≠ 0) (hA : A ^ (D + 1) = 1 → A = 1)
    (hne : ¬ (A = 1 ∧ δx = 0 ∧ (∀ i < bs.length, δs.getD i 0 = 0) ∧ δt = 0)) :
    (univ.filter fun x : F => (checkPoly D A δx δt bs δs).eval x = 0).card ≤ D + 2 := by
  have hP := checkPoly_ne_zero D A δx δt bs δs hD hodd hA0 hA hne
  calc (univ.filter fun x : F => (checkPoly D A δx δt bs δs).eval x = 0).card
      ≤ (checkPoly D A δx δt bs δs).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter] at hx
        simpa [Multiset.mem_toFinset, mem_roots hP] using hx.2
    _ ≤ (checkPoly D A δx δt bs δs).roots.card := Multiset.toFinset_card_le _
    _ ≤ (checkPoly D A δx δt bs δs).natDegree := card_roots' _
    _ ≤ D + 2 := natDegree_checkPoly D A δx δt bs δs hD

end Amd
end QedShare
