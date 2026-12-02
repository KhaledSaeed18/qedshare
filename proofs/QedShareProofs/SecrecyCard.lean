import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import QedShare.Shamir.Secrecy

/-!
# Perfect secrecy, counting form

The core theorem `perfect_secrecy` gives a self-inverse map `σ = shift T s s'` on randomness that
keeps randomness valid and turns the shares at `T` for secret `s` into the shares at `T` for
secret `s'`. Here we turn that bijection into a statement about counts:

* `validRand_finite`: there are only finitely many valid random choices, so counting them makes
  sense (`Set.ncard` of an infinite set would be `0`).
* `perfect_secrecy_card`: for any view of the shares at `T` (at most `k − 1` indices), exactly as
  many valid random choices give that view for secret `s` as for secret `s'`.

With the randomness drawn uniformly from the valid choices, the probability of a view is that
count divided by the (fixed) number of valid choices. So every view of `k − 1` shares is equally
likely whatever the secret is.
-/

namespace QedShare
namespace Shamir

open Poly

/-- There are only 256 field elements. -/
instance : Finite GF256 :=
  Finite.of_injective (fun g : GF256 => g.val.toFin) fun _ _ h => GF256.ext (UInt8.toFin_inj.mp h)

/-- For fixed parameters and secret length there are only finitely many valid random choices. -/
theorem validRand_finite (p : Params) (len : Nat) : {r | ValidRand p len r}.Finite := by
  refine (Set.finite_range
    fun f : Fin len → Fin (p.k - 1) → GF256 => List.ofFn fun i => List.ofFn (f i)).subset ?_
  rintro r ⟨hlen, hcoef⟩
  have hq : ∀ (i : Fin len), (r[i.1]'(by omega)).length = p.k - 1 :=
    fun i => hcoef _ (List.getElem_mem _)
  refine ⟨fun i j => (r[i.1]'(by omega))[j.1]'(by rw [hq i]; exact j.2), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    apply List.ext_getElem
    · simp only [List.getElem_ofFn, List.length_ofFn]
      exact (hq ⟨i, by simpa using h1⟩).symm
    · intro j _ _
      simp

/-- **Perfect secrecy, counting form.** Fix a set `T` of at most `k − 1` nonzero share indices,
two secrets `s`, `s'` of the same length, and any view (the shares at `T`). Then the number of
valid random choices that produce this view from `s` equals the number that produce it from
`s'`. (Both numbers are finite by `validRand_finite`.) -/
theorem perfect_secrecy_card (p : Params) (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0)
    (hk : T.length ≤ p.k - 1) (s s' : List GF256) (hs : s.length = s'.length)
    (view : List Share) :
    {r | ValidRand p s.length r ∧ T.map (shareAt s r) = view}.ncard =
      {r | ValidRand p s'.length r ∧ T.map (shareAt s' r) = view}.ncard := by
  rw [← hs]
  refine Set.ncard_congr (fun r _ => shift T s s' r) ?_ ?_ ?_
  · rintro r ⟨hr, hv⟩
    exact ⟨shift_valid p T hk s s' hs r hr, (view_shift T hT s s' hs r) ▸ hv⟩
  · rintro a b ⟨ha, _⟩ ⟨hb, _⟩ hab
    rw [← shift_shift p T hk s s' a ha hs, hab, shift_shift p T hk s s' b hb hs]
  · rintro r ⟨hr, hv⟩
    refine ⟨shift T s s' r, ⟨shift_valid p T hk s s' hs r hr, ?_⟩, shift_shift p T hk s s' r hr hs⟩
    rw [view_shift T hT s s' hs, shift_shift p T hk s s' r hr hs, hv]

end Shamir
end QedShare
