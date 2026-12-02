import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import QedShareProofs.Field

/-!
# From coefficient lists to Mathlib polynomials

`toPoly p` is the Mathlib polynomial with coefficient list `p`. Evaluation agrees with our Horner
`eval`, and a list of length `m` gives a polynomial of degree `< m`. This is the bridge that lets
Mathlib's interpolation theorems talk about our `Poly.eval`.
-/

namespace QedShare.Poly

open Polynomial

/-- The Mathlib polynomial `c₀ + c₁·X + … ` with coefficient list `p` (lowest degree first). -/
noncomputable def toPoly : Poly → GF256[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

/-- Evaluating `toPoly p` (Mathlib) is our Horner evaluation. -/
theorem eval_toPoly (p : Poly) (x : GF256) : (toPoly p).eval x = eval p x := by
  induction p with
  | nil => simp [toPoly]
  | cons c cs ih => simp [toPoly, ih]

/-- A coefficient list of length `m` gives a polynomial of degree `< m`. -/
theorem degree_toPoly_lt (p : Poly) : (toPoly p).degree < p.length := by
  induction p with
  | nil => simp [toPoly]
  | cons c cs ih =>
    simp only [toPoly, List.length_cons]
    calc (C c + X * toPoly cs).degree
        ≤ max (C c).degree (X * toPoly cs).degree := degree_add_le _ _
      _ < (cs.length + 1 : ℕ) := by
        apply max_lt
        · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos _)
        · rw [degree_mul, degree_X]
          have := ih
          cases h : (toPoly cs).degree with
          | bot => simp
          | coe d =>
            rw [h] at this
            have hd : d < cs.length := WithBot.coe_lt_coe.mp this
            rw [← Nat.cast_withBot d]
            exact_mod_cast (by omega : 1 + d < cs.length + 1)

end QedShare.Poly
