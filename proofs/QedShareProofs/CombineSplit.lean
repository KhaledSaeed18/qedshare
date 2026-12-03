import QedShareProofs.Interpolate

/-!
# Combining the shares of a split gives back the secret

`combine_split`: take any `k` or more shares, with distinct indices, from one successful `split`.
Then `combine` accepts them and returns exactly the secret.

Proof: every check in `combine` passes (`split` never makes index `0`, and all payloads have the
secret's length). For each secret byte `b`, the payload values of the chosen shares are the values
of that byte's polynomial `secret[b] :: rand[b]` at the share indices. That polynomial has `k`
coefficients and there are at least `k` distinct points, so `interpolate_correct` says the
Lagrange sum is the polynomial's value at `0`, which is `secret[b]`.

The consistency check ([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)) passes too: `interpolateSharesAt_genuine` says that `k` or more
genuine shares, interpolated at any index `z`, give exactly the genuine share at `z`. So every
share after the first `k` fits (`combine_consistent_split`).
-/

namespace QedShare
namespace Shamir

open Poly

/-- Every share from a successful `split` is the share at one of the indices `1 … n`. -/
theorem mem_split {p : Params} {secret : List GF256} {rand : List Poly} {shares : List Share}
    {sh : Share} (h : split p secret rand = .ok shares) (hsh : sh ∈ shares) :
    ∃ x ∈ indices p.n, sh = shareAt secret rand x := by
  obtain ⟨_, rfl⟩ := split_eq h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsh
  exact ⟨x, hx, rfl⟩

/-- Byte `b` of the share at `x` is the value at `x` of byte `b`'s polynomial. -/
theorem shareAt_getD (secret : List GF256) (rand : List Poly) (x : GF256) (b : Nat)
    (hb : b < secret.length) (hr : rand.length = secret.length) :
    (shareAt secret rand x).ys.getD b 0 = eval (secret[b] :: rand[b]'(hr ▸ hb)) x := by
  simp [shareAt, List.getD_eq_getElem?_getD, hb, hr ▸ hb]

/-- `k` or more genuine shares (each is the value of the split's polynomials at its own index),
with distinct indices, interpolated at any point `z`, give the genuine payload at `z`. -/
theorem interpolateSharesAt_genuine {p : Params} {secret : List GF256} {rand : List Poly}
    (hv : ValidRand p secret.length rand) (base : List Share)
    (hg : ∀ sh ∈ base, sh = shareAt secret rand sh.x) (hnd : (base.map (·.x)).Nodup)
    (hk : p.k ≤ base.length) (z : GF256) :
    interpolateSharesAt z base = (shareAt secret rand z).ys := by
  obtain ⟨hrl, hrk⟩ := hv
  have hne : base ≠ [] := by
    rintro rfl
    have := p.hk
    simp at hk
    omega
  have hlenS : ∀ x, (shareAt secret rand x).ys.length = secret.length := by
    intro x; simp [shareAt, hrl]
  have hhead : (base.head?.map (·.ys.length)).getD 0 = secret.length := by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    rw [hg c (by simp), hlenS]
  apply List.ext_getElem
  · simp [interpolateSharesAt, hhead, hlenS]
  · intro b h1 h2
    have hb : b < secret.length := by rw [hlenS] at h2; exact h2
    have hrb : b < rand.length := hrl ▸ hb
    have hvals : base.map (fun sh => sh.ys.getD b 0)
        = (base.map (·.x)).map (eval (secret[b] :: rand[b])) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro sh hsh
      rw [hg sh hsh]
      exact shareAt_getD secret rand _ b hb hrl
    have hflen : (secret[b] :: rand[b]).length ≤ (base.map (·.x)).length := by
      have := hrk _ (List.getElem_mem hrb)
      have := p.hk
      simp only [List.length_cons, List.length_map]
      omega
    simp only [interpolateSharesAt, List.getElem_map, List.getElem_range]
    rw [hvals]
    change interpolateAt _ _ _ = _
    rw [interpolateAt_correct _ _ hnd hflen, ← shareAt_getD secret rand z b hb hrl,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Consistency of genuine shares.** Any `k` or more shares with distinct indices, taken from
one successful `split`, pass `combine`'s consistency check: every share after the first `k` lies
on the polynomials rebuilt from the first `k`. -/
theorem combine_consistent_split {p : Params} {secret : List GF256} {rand : List Poly}
    {shares chosen : List Share} (h : split p secret rand = .ok shares)
    (hsub : ∀ sh ∈ chosen, sh ∈ shares) (hnd : (chosen.map (·.x)).Nodup)
    (hk : p.k ≤ chosen.length) :
    consistent p.k chosen = true := by
  have hv := (split_eq h).1
  have hg : ∀ sh ∈ chosen, sh = shareAt secret rand sh.x := by
    intro sh hsh
    obtain ⟨x, _, rfl⟩ := mem_split h (hsub sh hsh)
    rfl
  rw [consistent, List.all_eq_true]
  intro sh hsh
  have hbase := interpolateSharesAt_genuine hv (chosen.take p.k)
    (fun s hs => hg s (List.mem_of_mem_take hs))
    (hnd.sublist ((List.take_sublist _ _).map _))
    (by simp; omega) sh.x
  rw [fits, sameBytes_iff, hbase, ← hg sh (List.mem_of_mem_drop hsh)]

/-- **Correctness.** Any `k` or more shares with distinct indices, taken from one successful
`split`, make `combine` return exactly the secret. -/
theorem combine_split {p : Params} {secret : List GF256} {rand : List Poly}
    {shares chosen : List Share} (h : split p secret rand = .ok shares)
    (hsub : ∀ sh ∈ chosen, sh ∈ shares) (hnd : (chosen.map (·.x)).Nodup)
    (hk : p.k ≤ chosen.length) :
    combine p.k chosen = .ok secret := by
  obtain ⟨⟨hrl, hrk⟩, _⟩ := split_eq h
  have hlen : ∀ sh ∈ chosen, sh.ys.length = secret.length :=
    fun sh hsh => (split_length h).2 sh (hsub sh hsh)
  have hx0 : ∀ sh ∈ chosen, sh.x ≠ 0 := fun sh hsh => split_no_zero_index h sh (hsub sh hsh)
  have hne : chosen ≠ [] := by
    rintro rfl
    have := p.hk
    simp at hk
    omega
  have hhead : (chosen.head?.map (·.ys.length)).getD 0 = secret.length := by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [hlen c (by simp)]
  -- Every check in `combine` passes.
  have hlt : ¬ chosen.length < p.k := by omega
  have hany : chosen.any (·.x == 0) = false := by
    rw [List.any_eq_false]
    intro sh hsh
    simpa using hx0 sh hsh
  have hall : chosen.all (·.ys.length == (chosen.head?.map (·.ys.length)).getD 0) = true := by
    rw [hhead, List.all_eq_true]
    intro sh hsh
    simp [hlen sh hsh]
  have hcons := combine_consistent_split h hsub hnd hk
  have hcomb : combine p.k chosen = .ok (interpolateShares chosen) := by
    unfold combine
    rw [hall]
    simp [hlt, hany, hnd, hcons]
  rw [hcomb]
  congr 1
  -- Each byte is rebuilt by Lagrange interpolation.
  apply List.ext_getElem
  · simp [interpolateShares, hhead]
  · intro b h1 hb
    have hrb : b < rand.length := hrl ▸ hb
    have hvals : chosen.map (fun sh => sh.ys.getD b 0)
        = (chosen.map (·.x)).map (eval (secret[b] :: rand[b])) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro sh hsh
      obtain ⟨x, _, rfl⟩ := mem_split h (hsub sh hsh)
      exact shareAt_getD secret rand x b hb hrl
    have hflen : (secret[b] :: rand[b]).length ≤ (chosen.map (·.x)).length := by
      have := hrk _ (List.getElem_mem hrb)
      have := p.hk
      simp only [List.length_cons, List.length_map]
      omega
    simp only [interpolateShares, List.getElem_map, List.getElem_range]
    rw [hvals]
    change interpolateAtZero _ _ = _
    rw [interpolate_correct _ _ hnd hflen, eval_zero]

end Shamir
end QedShare
