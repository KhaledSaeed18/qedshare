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
  have hcomb : combine p.k chosen = .ok (interpolateShares chosen) := by
    unfold combine
    rw [hall]
    simp [hlt, hany, hnd]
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
