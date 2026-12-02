/-!
# Parameters

A split is described by the threshold `k` (how many shares rebuild the secret) and the number of
shares `n`. Valid parameters satisfy `2 ≤ k ≤ n ≤ 255`: at most 255 shares, because share indices
are the nonzero elements of GF(2⁸).
-/

namespace QedShare
namespace Shamir

/-- Validated split parameters: threshold `k` and share count `n`, with `2 ≤ k ≤ n ≤ 255`. -/
structure Params where
  /-- Threshold: any `k` shares rebuild the secret; `k − 1` reveal nothing. -/
  k : Nat
  /-- Number of shares produced. -/
  n : Nat
  hk : 2 ≤ k
  hkn : k ≤ n
  hn : n ≤ 255
  deriving Repr

/-- Build parameters, or `none` if `k`, `n` are out of range. -/
def Params.mk? (k n : Nat) : Option Params :=
  if h : 2 ≤ k ∧ k ≤ n ∧ n ≤ 255 then some ⟨k, n, h.1, h.2.1, h.2.2⟩ else none

/-- `Params.mk? k n` succeeds exactly when `2 ≤ k ≤ n ≤ 255`. -/
theorem Params.mk?_isSome_iff (k n : Nat) :
    (Params.mk? k n).isSome ↔ 2 ≤ k ∧ k ≤ n ∧ n ≤ 255 := by
  unfold Params.mk?
  split <;> simp_all

end Shamir
end QedShare
