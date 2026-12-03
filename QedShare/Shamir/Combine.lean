import QedShare.Shamir.Split

/-!
# Combining shares

`combine k shares` checks the shares, then rebuilds each secret byte with Lagrange interpolation
at `0`. The Lagrange weights depend only on the (public) share indices, so they are computed once.

Checks, in order:
1. at least `k` shares,
2. no share has index `0`,
3. no two shares have the same index,
4. all payloads have the same length.

Correctness (`combine_split`) is proved in the `proofs/` package (ADR 0004).
-/

namespace QedShare
namespace Shamir

open Poly

/-- Why `combine` refused the shares. -/
inductive CombineError where
  /-- Fewer than `k` shares were given. -/
  | tooFewShares
  /-- A share has index `0`, which `split` never produces. -/
  | zeroIndex
  /-- Two shares have the same index. -/
  | duplicateIndex
  /-- The share payloads have different lengths. -/
  | lengthMismatch
  deriving DecidableEq, Repr

/-- Rebuild the secret from shares whose indices and payload lengths are already checked:
byte `b` is `Σᵢ wᵢ · ysᵢ[b]` with the Lagrange weights `wᵢ` of the indices. -/
def interpolateShares (shares : List Share) : List GF256 :=
  let ws := lagrangeWeights (shares.map (·.x))
  let len := (shares.head?.map (·.ys.length)).getD 0
  (List.range len).map fun b => dot ws (shares.map fun sh => sh.ys.getD b 0)

/-- Fast version of `interpolateShares`, used by compiled code. The specification reads byte `b`
of each payload with `List.getD`, which walks the list, so the whole rebuild is quadratic in the
secret length. Here every payload is turned into an `Array` once, and `Array.getD` is
constant-time. -/
def interpolateSharesFast (shares : List Share) : List GF256 :=
  let ws := lagrangeWeights (shares.map (·.x))
  let len := (shares.head?.map (·.ys.length)).getD 0
  let payloads := shares.map (·.ys.toArray)
  (List.range len).map fun b => dot ws (payloads.map fun a => a.getD b 0)

/-- The fast rebuild computes exactly the specification. Marked `@[csimp]`, so the compiler runs
`interpolateSharesFast` wherever the code says `interpolateShares`, while every theorem
(including `combine_split`) stays about the readable `interpolateShares`. -/
@[csimp] theorem interpolateShares_eq_fast : @interpolateShares = @interpolateSharesFast := by
  funext shares
  simp [interpolateShares, interpolateSharesFast, List.map_map, Function.comp_def]

/-- Rebuild a secret from shares, with threshold `k`. Returns an error instead of a wrong
answer whenever the shares are obviously unusable. -/
def combine (k : Nat) (shares : List Share) : Except CombineError (List GF256) :=
  if shares.length < k then .error .tooFewShares
  else if shares.any (·.x == 0) then .error .zeroIndex
  else if !(shares.map (·.x)).Nodup then .error .duplicateIndex
  else if !shares.all (·.ys.length == (shares.head?.map (·.ys.length)).getD 0) then
    .error .lengthMismatch
  else .ok (interpolateShares shares)

/-- `combine k shares` fails when there are fewer than `k` shares. -/
theorem combine_rejects_too_few (k : Nat) (shares : List Share) (h : shares.length < k) :
    combine k shares = .error .tooFewShares := by
  simp [combine, h]

/-- `combine` never succeeds when a share has index `0`. -/
theorem combine_rejects_zero_index (k : Nat) (shares : List Share)
    (h : ∃ sh ∈ shares, sh.x = 0) : ∀ v, combine k shares ≠ .ok v := by
  intro v hv
  obtain ⟨sh, hsh, hx⟩ := h
  have hany : shares.any (·.x == 0) = true := List.any_eq_true.mpr ⟨sh, hsh, by simp [hx]⟩
  unfold combine at hv
  rw [hany] at hv
  split at hv
  · cases hv
  · simp at hv

/-- `combine` never succeeds when two shares have the same index. -/
theorem combine_rejects_duplicates (k : Nat) (shares : List Share)
    (h : ¬ (shares.map (·.x)).Nodup) : ∀ v, combine k shares ≠ .ok v := by
  intro v hv
  unfold combine at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · simp [h] at hv

end Shamir
end QedShare
