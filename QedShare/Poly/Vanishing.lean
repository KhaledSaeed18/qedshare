import QedShare.Poly.Arith

/-!
# The vanishing polynomial

For a list `T` of nonzero points, `vanishing T = Πₜ (1 + x·t⁻¹)`.

* It equals `1` at `x = 0`.
* It equals `0` at every `t ∈ T`, because the factor for `t` is `1 + t·t⁻¹ = 1 + 1 = 0`.
* It has `|T| + 1` coefficients (degree `|T|`).

This is the polynomial `g` in the proof of `perfect_secrecy` ([README: Guarantees](https://github.com/KhaledSaeed18/qedshare#guarantees)).
(In characteristic 2, `1 − x/t` and `1 + x/t` are the same thing.)
-/

namespace QedShare
namespace Poly

open GF256

/-- The linear factor `1 + t⁻¹·x`: it is `1` at `x = 0` and `0` at `x = t` (when `t ≠ 0`). -/
def factor (t : GF256) : Poly := [1, inv t]

/-- `vanishing T = Πₜ∈T (1 + t⁻¹·x)`. -/
def vanishing : List GF256 → Poly
  | [] => [1]
  | t :: ts => mul (factor t) (vanishing ts)

/-- The factor `1 + X·t⁻¹` at `x` is `1 + x·t⁻¹`. -/
theorem eval_factor (t x : GF256) : eval (factor t) x = 1 + x * inv t := by
  simp [factor, mul_zero, add_zero]

/-- Every factor is `1` at `0`. -/
theorem eval_factor_zero (t : GF256) : eval (factor t) 0 = 1 := by
  rw [eval_factor, zero_mul, add_zero]

/-- The factor for `t ≠ 0` is `0` at `t`. -/
theorem eval_factor_self (t : GF256) (h : t ≠ 0) : eval (factor t) t = 0 := by
  rw [eval_factor, mul_inv t h, add_self]

/-- The vanishing polynomial is `1` at `0` and `0` on every point of `T` (all points nonzero). -/
theorem eval_vanishing (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) :
    eval (vanishing T) 0 = 1 ∧ ∀ t ∈ T, eval (vanishing T) t = 0 := by
  induction T with
  | nil => exact ⟨by simp [vanishing, mul_zero, add_zero], by simp⟩
  | cons u us ih =>
    have hu : u ≠ 0 := hT u (List.mem_cons_self ..)
    have ⟨h0, hmem⟩ := ih (fun t ht => hT t (List.mem_cons_of_mem u ht))
    refine ⟨?_, ?_⟩
    · rw [vanishing, eval_mul, eval_factor_zero, h0, one_mul]
    · intro t ht
      rw [vanishing, eval_mul]
      cases List.mem_cons.mp ht with
      | inl h => subst h; rw [eval_factor_self t hu, zero_mul]
      | inr h => rw [hmem t h, mul_zero]

/-! ## Length (degree) bookkeeping -/

/-- The sum of two coefficient lists is as long as the longer one. -/
theorem length_add (p q : Poly) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp [ih, Nat.succ_max_succ]

/-- Scaling a polynomial keeps its number of coefficients. -/
theorem length_smul (c : GF256) (p : Poly) : (smul c p).length = p.length := by
  simp [smul]

/-- Multiplying by a linear factor adds one coefficient. -/
theorem length_mul_factor (t : GF256) (q : Poly) (hq : q ≠ []) :
    (mul (factor t) q).length = q.length + 1 := by
  have : q.length ≥ 1 := List.length_pos_iff.mpr hq
  simp only [factor, mul, length_add, length_smul, List.length_cons, List.length_nil]
  omega

/-- `vanishing T` has exactly `|T| + 1` coefficients. -/
theorem length_vanishing (T : List GF256) : (vanishing T).length = T.length + 1 := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    have hne : vanishing ts ≠ [] := by
      intro h; rw [h] at ih; simp at ih
    rw [vanishing, length_mul_factor t _ hne, ih, List.length_cons]

end Poly
end QedShare
