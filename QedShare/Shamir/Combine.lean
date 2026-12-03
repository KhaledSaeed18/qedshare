import QedShare.Shamir.Split

/-!
# Combining shares

`combine k shares` checks the shares, then rebuilds each secret byte with Lagrange interpolation
at `0`. The Lagrange weights depend only on the (public) share indices, so they are computed once.

Checks, in order:
1. at least `k` shares,
2. no share has index `0`,
3. no two shares have the same index,
4. all payloads have the same length,
5. **consistency** ([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)): every share after the first `k` lies on the polynomials rebuilt
   from the first `k`, i.e. its payload equals `interpolateSharesAt x (shares.take k)` at its
   index `x`.

Check 5 catches a forged or wrong share whenever at least `k` of the given shares are genuine,
so giving `combine` more than `k` shares protects against cheating shareholders. With exactly
`k` shares there is nothing to compare against, and the check always passes.

Correctness (`combine_split`) and forgery detection (`combine_detects_forgery`) are proved in the
`proofs/` package, which uses Mathlib ([README: Guarantees](https://github.com/KhaledSaeed18/qedshare#guarantees)).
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
  /-- The shares do not all lie on one polynomial of degree `< k`: at least one of them is
  wrong or forged (only possible to see with more than `k` shares). -/
  | inconsistent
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

/-- The payload that a share at index `z` would have, rebuilt from `shares` by Lagrange
interpolation at `z`: byte `b` is `Σᵢ wᵢ(z) · ysᵢ[b]`. -/
def interpolateSharesAt (z : GF256) (shares : List Share) : List GF256 :=
  let ws := lagrangeWeightsAt z (shares.map (·.x))
  let len := (shares.head?.map (·.ys.length)).getD 0
  (List.range len).map fun b => dot ws (shares.map fun sh => sh.ys.getD b 0)

/-- Fast version of `interpolateSharesAt` (payloads as arrays), as for `interpolateShares`. -/
def interpolateSharesAtFast (z : GF256) (shares : List Share) : List GF256 :=
  let ws := lagrangeWeightsAt z (shares.map (·.x))
  let len := (shares.head?.map (·.ys.length)).getD 0
  let payloads := shares.map (·.ys.toArray)
  (List.range len).map fun b => dot ws (payloads.map fun a => a.getD b 0)

/-- The fast version computes exactly the specification (`@[csimp]`: compiled code runs it). -/
@[csimp] theorem interpolateSharesAt_eq_fast :
    @interpolateSharesAt = @interpolateSharesAtFast := by
  funext z shares
  simp [interpolateSharesAt, interpolateSharesAtFast, List.map_map, Function.comp_def]

/-- Equality of two byte lists, without stopping at the first difference: the XOR of each pair
is OR-ed into one accumulator, and only the final result is tested. Share payloads are secret, so
the time taken should not depend on where they differ. -/
def sameBytes (a b : List GF256) : Bool :=
  a.length == b.length && (List.zipWith (fun u v => (u + v).val) a b).foldl (· ||| ·) 0 == 0

/-- The OR of a list of bytes (starting from `acc`) is `0` exactly when `acc` and every byte
are `0`. -/
theorem foldl_or_eq_zero (l : List UInt8) (acc : UInt8) :
    l.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ ∀ d ∈ l, d = 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldl_cons, ih, UInt8.or_eq_zero_iff, List.mem_cons, forall_eq_or_imp,
      and_assoc]

/-- `sameBytes` is equality. -/
theorem sameBytes_iff (a b : List GF256) : sameBytes a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [sameBytes]
  | cons u a ih =>
    cases b with
    | nil => simp [sameBytes]
    | cons v b =>
      have hb := ih b
      simp only [sameBytes, Bool.and_eq_true, beq_iff_eq] at hb ⊢
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zipWith_cons_cons,
        foldl_or_eq_zero, List.cons.injEq] at hb ⊢
      constructor
      · rintro ⟨hlen, -, hall⟩
        refine ⟨?_, hb.mp ⟨hlen, by simp, fun d hd => hall d (List.mem_cons_of_mem _ hd)⟩⟩
        have := hall _ List.mem_cons_self
        exact GF256.ext (by simpa [UInt8.xor_eq_zero_iff] using this)
      · rintro ⟨rfl, rfl⟩
        obtain ⟨hlen, -, hall⟩ := hb.mpr rfl
        refine ⟨hlen, by simp, ?_⟩
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · simp
        · exact hall d hd

/-- Does share `sh` lie on the polynomials rebuilt from `base`? -/
def fits (base : List Share) (sh : Share) : Bool :=
  sameBytes (interpolateSharesAt sh.x base) sh.ys

/-- Every share after the first `k` lies on the polynomials rebuilt from the first `k`. -/
def consistent (k : Nat) (shares : List Share) : Bool :=
  (shares.drop k).all (fits (shares.take k))

/-- Rebuild a secret from shares, with threshold `k`. Returns an error instead of a wrong
answer whenever the shares are obviously unusable. -/
def combine (k : Nat) (shares : List Share) : Except CombineError (List GF256) :=
  if shares.length < k then .error .tooFewShares
  else if shares.any (·.x == 0) then .error .zeroIndex
  else if !(shares.map (·.x)).Nodup then .error .duplicateIndex
  else if !shares.all (·.ys.length == (shares.head?.map (·.ys.length)).getD 0) then
    .error .lengthMismatch
  else if !consistent k shares then .error .inconsistent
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

/-- With exactly `k` shares there is nothing to compare, so the consistency check passes. -/
theorem consistent_of_length_le (k : Nat) (shares : List Share) (h : shares.length ≤ k) :
    consistent k shares = true := by
  simp [consistent, List.drop_eq_nil_of_le h]

/-- `combine` never succeeds when a share after the first `k` does not lie on the polynomials
rebuilt from the first `k`. -/
theorem combine_rejects_inconsistent (k : Nat) (shares : List Share) (sh : Share)
    (hsh : sh ∈ shares.drop k) (hfit : interpolateSharesAt sh.x (shares.take k) ≠ sh.ys) :
    ∀ v, combine k shares ≠ .ok v := by
  intro v hv
  have hc : consistent k shares = false := by
    rw [consistent, List.all_eq_false]
    exact ⟨sh, hsh, by simpa [fits, sameBytes_iff] using hfit⟩
  unfold combine at hv
  simp only [hc] at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · split at hv
      · cases hv
      · split at hv
        · cases hv
        · simp at hv

end Shamir
end QedShare
