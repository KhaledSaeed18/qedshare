import QedShare.Shamir.Split

/-!
# Perfect secrecy

**Claim.** Fix any set `T` of at most `k − 1` nonzero share indices, and any two secrets `s`, `s'`
of the same length. There is a bijection `σ` on the randomness such that the shares at `T` made
from `(s, r)` are *exactly* the shares at `T` made from `(s', σ r)`.

So every possible view of `k − 1` shares is produced by the same number of random choices for
`s` as for `s'`. With uniform randomness, the shares are equally likely whatever the secret is:
they reveal nothing about it.

**Construction.** Let `g = vanishing T = 1 + x·gₜ(x)`. Then `g(0) = 1` and `g(t) = 0` for
`t ∈ T`, so `t·gₜ(t) = 1` on `T`. For each secret byte, `σ` adds `(s + s')·gₜ` to the random
coefficients `r`. The byte's polynomial becomes `s' + x·r(x) + (s + s')·x·gₜ(x)`. At any `t ∈ T`
that is `s' + t·r(t) + (s + s') = s + t·r(t)`, the old value. Adding the same thing twice cancels
(characteristic 2), so `σ ∘ σ = id`: `σ` is its own inverse.
-/

namespace QedShare
namespace Shamir

open Poly GF256

/-- The non-constant part `gₜ` of the vanishing polynomial `g = 1 + x·gₜ`. -/
def vanishingTail (T : List GF256) : Poly := (vanishing T).tail

/-- The randomness bijection of the secrecy proof: add `(sᵦ + s'ᵦ)·gₜ` to byte `b`'s coefficients. -/
def shift (T : List GF256) (s s' : List GF256) (rand : List Poly) : List Poly :=
  List.zipWith (fun d r => Poly.add r (smul d (vanishingTail T)))
    (List.zipWith (· + ·) s s') rand

/-! ## The key identity: `t · gₜ(t) = 1` on `T` -/

/-- The vanishing polynomial has constant term `1`: it is `1` followed by `vanishingTail`. -/
theorem vanishing_eq_cons (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) :
    vanishing T = 1 :: vanishingTail T := by
  have h0 := (eval_vanishing T hT).1
  have hlen := length_vanishing T
  unfold vanishingTail
  cases h : vanishing T with
  | nil => rw [h] at hlen; simp at hlen
  | cons c cs => rw [h, eval_zero] at h0; simp [h0]

/-- At each `t ∈ T`, `t · vanishingTail(t) = 1` (because `vanishing(t) = 0`). -/
theorem mul_eval_vanishingTail (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (t : GF256) (ht : t ∈ T) :
    t * eval (vanishingTail T) t = 1 := by
  have h := (eval_vanishing T hT).2 t ht
  rw [vanishing_eq_cons T hT, eval_cons] at h
  -- h : 1 + y = 0, so y = 1
  generalize t * eval (vanishingTail T) t = y at h ⊢
  have := congrArg (· + 1) h
  rw [zero_add, add_comm 1 y, add_assoc, add_self, add_zero] at this
  exact this

/-- One secret byte: shifting the coefficients does not change the value at a point of `T`. -/
theorem eval_shift_byte (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (t : GF256) (ht : t ∈ T)
    (s s' : GF256) (r : Poly) :
    eval (s' :: Poly.add r (smul (s + s') (vanishingTail T))) t = eval (s :: r) t := by
  rw [eval_cons, eval_cons, eval_add, eval_smul, mul_add, ← mul_assoc, mul_comm t (s + s'),
    mul_assoc, mul_eval_vanishingTail T hT t ht, mul_one]
  generalize t * eval r t = y
  ext; simp only [val_add]; bv_decide

/-! ## Shape and involution -/

/-- `vanishingTail T` has one coefficient per element of `T`. -/
theorem length_vanishingTail (T : List GF256) : (vanishingTail T).length = T.length := by
  simp [vanishingTail, length_vanishing]

/-- Adding the same polynomial twice cancels (characteristic 2). -/
theorem add_add_cancel (r q : Poly) (h : q.length ≤ r.length) : Poly.add (Poly.add r q) q = r := by
  induction r generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a r ih =>
    cases q with
    | nil => simp
    | cons b q =>
      simp only [add_cons_cons, List.length_cons] at h ⊢
      rw [ih q (by omega), add_assoc, add_self, add_zero]

/-- `shift` keeps one random polynomial per secret byte. -/
theorem length_shift (T s s' : List GF256) (rand : List Poly) :
    (shift T s s' rand).length = min (min s.length s'.length) rand.length := by
  simp [shift]

/-- `shift` turns valid randomness into valid randomness (right count, right lengths). -/
theorem shift_valid (p : Params) (T : List GF256) (hk : T.length ≤ p.k - 1)
    (s s' : List GF256) (hs : s.length = s'.length) (rand : List Poly)
    (hr : ValidRand p s.length rand) : ValidRand p s.length (shift T s s' rand) := by
  obtain ⟨hlen, hcoef⟩ := hr
  refine ⟨by simp [length_shift, hlen, ← hs], ?_⟩
  intro q hq
  simp only [shift, List.mem_iff_getElem, List.getElem_zipWith, List.length_zipWith] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  rw [length_add, length_smul, length_vanishingTail, hcoef _ (List.getElem_mem ..)]
  omega

/-- `shift` is its own inverse, so it is a bijection on randomness. -/
theorem shift_shift (p : Params) (T : List GF256) (hk : T.length ≤ p.k - 1)
    (s s' : List GF256) (rand : List Poly) (hr : ValidRand p s.length rand)
    (hs : s.length = s'.length) : shift T s s' (shift T s s' rand) = rand := by
  obtain ⟨hlen, hcoef⟩ := hr
  apply List.ext_getElem
  · simp [length_shift, hlen, ← hs]
  · intro i h1 h2
    simp only [shift, List.getElem_zipWith]
    apply add_add_cancel
    rw [length_smul, length_vanishingTail, hcoef _ (List.getElem_mem ..)]
    omega

/-- The shares at `T` are the same for `(s, r)` and `(s', shift r)`. -/
theorem view_shift (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (s s' : List GF256)
    (hs : s.length = s'.length) (rand : List Poly) :
    T.map (shareAt s rand) = T.map (shareAt s' (shift T s s' rand)) := by
  apply List.map_congr_left
  intro t ht
  simp only [shareAt, Share.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [shift, hs]
  · intro i h1 h2
    simp only [List.getElem_zipWith, shift]
    exact (eval_shift_byte T hT t ht _ _ _).symm

/-- **Perfect secrecy.** For any set `T` of at most `k − 1` nonzero share indices and any two
secrets `s`, `s'` of the same length, the map `σ = shift T s s'` on randomness

1. maps valid randomness to valid randomness,
2. is its own inverse (so it is a bijection), and
3. makes the shares at `T` for secret `s` with randomness `r` equal to the shares at `T` for
   secret `s'` with randomness `σ r`.

Hence every view of `k − 1` shares is equally consistent with every secret. -/
theorem perfect_secrecy (p : Params) (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0)
    (hk : T.length ≤ p.k - 1) (s s' : List GF256) (hs : s.length = s'.length) :
    (∀ r, ValidRand p s.length r → ValidRand p s.length (shift T s s' r)) ∧
    (∀ r, ValidRand p s.length r → shift T s s' (shift T s s' r) = r) ∧
    (∀ r, T.map (shareAt s r) = T.map (shareAt s' (shift T s s' r))) :=
  ⟨fun r hr => shift_valid p T hk s s' hs r hr,
   fun r hr => shift_shift p T hk s s' r hr hs,
   fun r => view_shift T hT s s' hs r⟩

end Shamir
end QedShare
