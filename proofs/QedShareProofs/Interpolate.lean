import Mathlib.LinearAlgebra.Lagrange
import QedShareProofs.PolyBridge

/-!
# Lagrange interpolation is correct

`interpolate_correct`: if `f` has fewer coefficients than there are points, and the points are
distinct, then `interpolateAtZero xs (f(x₀), …, f(x_{m−1})) = f(0)`.

Proof: index the points by `Finset.range m`. Mathlib's `Lagrange.eq_interpolate` says `toPoly f`
equals its Lagrange interpolant through those points (because its degree is `< m` and the points
are distinct). Evaluating that interpolant at `0` gives exactly our weighted sum: our weight `wᵢ`
is the value at `0` of Mathlib's basis polynomial `Lagrange.basis`.
-/

namespace QedShare.Poly

open Finset
open Polynomial (C X)

theorem getD_of_lt {α : Type} (l : List α) (i : ℕ) (h : i < l.length) (d : α) :
    l.getD i d = l[i] := (List.getElem_eq_getD d).symm

/-- A list product over `List.range n` is a `Finset` product over `range n`. -/
theorem prodList_map_range (n : ℕ) (g : ℕ → GF256) :
    prodList ((List.range n).map g) = ∏ i ∈ range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, prod_range_succ, ← ih]
    simp only [prodList, List.foldr_append, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, _root_.mul_one]
    generalize g n = c
    induction (List.range n).map g with
    | nil => simp
    | cons a l ihl => simp only [List.foldr_cons, ihl, _root_.mul_assoc]

/-- A list sum over `List.range n` is a `Finset` sum over `range n`. -/
theorem sumList_map_range (n : ℕ) (g : ℕ → GF256) :
    sumList ((List.range n).map g) = ∑ i ∈ range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, sum_range_succ, ← ih]
    simp only [sumList, List.foldr_append, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, _root_.add_zero]
    generalize g n = c
    induction (List.range n).map g with
    | nil => simp
    | cons a l ihl => simp only [List.foldr_cons, ihl, _root_.add_assoc]

/-- `dot` of two lists of length `n` is `Σᵢ wsᵢ · ysᵢ`. -/
theorem dot_eq_sum (ws ys : List GF256) (h : ws.length = ys.length) :
    dot ws ys = ∑ i ∈ range ws.length, ws.getD i 0 * ys.getD i 0 := by
  induction ws generalizing ys with
  | nil => rfl
  | cons w ws ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.length_cons, sum_range_succ']
      simp only [dot, sumList, List.zipWith_cons_cons, List.foldr_cons, List.getD_cons_succ,
        List.getD_cons_zero] at ih ⊢
      rw [ih ys h, _root_.add_comm]

/-- Our weight `wᵢ` is the value at `0` of Mathlib's Lagrange basis polynomial. -/
theorem weight_eq_eval_basis (xs : List GF256) (i : ℕ) (hi : i < xs.length) :
    weight xs i = (Lagrange.basis (range xs.length) (fun j => xs.getD j 0) i).eval 0 := by
  rw [Lagrange.basis, Polynomial.eval_prod, weight, prodList_map_range,
    ← prod_erase_mul _ _ (mem_range.mpr hi)]
  simp only [↓reduceIte, _root_.mul_one]
  refine prod_congr rfl fun j hj => ?_
  simp only [ne_of_mem_erase hj, ↓reduceIte, Lagrange.basisDivisor, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  -- In GF(2⁸): `x - y = x + y` and `-x = x`.
  change xs.getD j 0 * GF256.inv (xs.getD j 0 + xs.getD i 0)
    = GF256.inv (xs.getD i 0 + xs.getD j 0) * xs.getD j 0
  rw [GF256.add_comm, GF256.mul_comm]

/-- **Lagrange interpolation at zero is correct.** If `f` has at most as many coefficients as
there are points, and the points are distinct, interpolating the values of `f` at the points
gives `f(0)`. -/
theorem interpolate_correct (f : Poly) (xs : List GF256) (hnd : xs.Nodup)
    (hlen : f.length ≤ xs.length) :
    interpolateAtZero xs (xs.map (Poly.eval f)) = Poly.eval f 0 := by
  set m := xs.length with hm
  set v : ℕ → GF256 := fun j => xs.getD j 0 with hv
  have hinj : Set.InjOn v (range m) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only [v, getD_of_lt _ _ hi, getD_of_lt _ _ hj] at hij
    exact (hnd.getElem_inj_iff).mp hij
  have hdeg : (toPoly f).degree < #(range m) := by
    rw [card_range]
    exact lt_of_lt_of_le (degree_toPoly_lt f) (by exact_mod_cast hlen)
  have key := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := range m) (v := v) hinj hdeg)
  rw [eval_toPoly] at key
  rw [key, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, interpolateAtZero,
    dot_eq_sum _ _ (by simp [lagrangeWeights])]
  simp only [lagrangeWeights, List.length_map, List.length_range]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Polynomial.eval_mul, Polynomial.eval_C, getD_of_lt _ _ (by simpa using hi'),
    getD_of_lt _ _ (by simpa using hi'), List.getElem_map, List.getElem_range,
    List.getElem_map, weight_eq_eval_basis xs i hi', eval_toPoly, _root_.mul_comm]
  rw [show v i = xs[i] from getD_of_lt _ _ hi' 0]

end QedShare.Poly
