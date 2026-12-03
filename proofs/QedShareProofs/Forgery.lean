import QedShareProofs.CombineSplit

/-!
# Forged shares are detected when `k` genuine shares are present

`combine_detects_forgery` ([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)): take a successful `split`, and give `combine` a list of
shares that contains `k` genuine shares of that split (distinct indices) plus at least one share
that is *not* the split's share at its own index (changed, forged, or from elsewhere). Then
`combine` refuses. This holds for every forgery: no probability, no computational assumption.

Proof, for each secret byte `b`:
1. If `combine` accepted, every given share lies on the polynomial `Q` rebuilt from the first `k`
   shares: the first `k` because interpolation at a node gives the node's value
   (`interpolateAt_node`), the rest because the consistency check passed.
2. The `k` genuine shares also lie on the split's polynomial `P = secret[b] :: rand[b]`.
3. `P` and `Q` both have degree `< k` and agree on `k` distinct points, so `P = Q`
   (`Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq`).
4. So every given share, the forged one included, has byte `b` equal to `P` at its index. With
   the lengths checked by `combine`, the forged share *is* the genuine share at its index:
   a contradiction.

With exactly `k` shares nothing can be compared, and a forgery can pass ([README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)).
-/

namespace QedShare
namespace Shamir

open Poly Finset

/-- What `combine` checked when it accepted: enough shares, distinct indices, equal payload
lengths, and consistency. -/
theorem combine_ok_facts {k : Nat} {shs : List Share} {v : List GF256}
    (h : combine k shs = .ok v) :
    k ≤ shs.length ∧ (shs.map (·.x)).Nodup ∧
      (∀ sh ∈ shs, sh.ys.length = (shs.head?.map (·.ys.length)).getD 0) ∧
      consistent k shs = true := by
  unfold combine at h
  split_ifs at h with h1 h2 h3 h4 h5
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, Bool.not_eq_false,
    List.all_eq_true, beq_iff_eq] at h3 h4 h5
  exact ⟨by omega, h3, h4, h5⟩

/-- Byte `b` of `interpolateSharesAt z base` is the interpolation at `z` of the bytes `b`. -/
theorem getD_interpolateSharesAt (z : GF256) (base : List Share) (b : Nat)
    (hb : b < (base.head?.map (·.ys.length)).getD 0) :
    (interpolateSharesAt z base).getD b 0
      = interpolateAt z (base.map (·.x)) (base.map (·.ys.getD b 0)) := by
  simp [interpolateSharesAt, interpolateAt, List.getD_eq_getElem?_getD, hb]

/-- If `combine` accepted, byte `b` of every given share is the interpolation, at the share's
index, of byte `b` of the first `k` shares. -/
theorem fits_all {k : Nat} {shs : List Share} (hnd : (shs.map (·.x)).Nodup)
    (hcons : consistent k shs = true) (b : Nat)
    (hb : b < ((shs.take k).head?.map (·.ys.length)).getD 0) :
    ∀ sh ∈ shs, sh.ys.getD b 0
      = interpolateAt sh.x ((shs.take k).map (·.x)) ((shs.take k).map (·.ys.getD b 0)) := by
  intro sh hsh
  rw [← List.take_append_drop k shs, List.mem_append] at hsh
  rcases hsh with hsh | hsh
  · -- One of the first `k`: interpolation at its own node.
    have hndb : ((shs.take k).map (·.x)).Nodup := hnd.sublist ((List.take_sublist _ _).map _)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsh
    have := interpolateAt_node ((shs.take k).map (·.x)) ((shs.take k).map (·.ys.getD b 0)) hndb
      (by simp) i (by simpa using hi)
    simp only [List.getElem_map] at this
    rw [this]
  · -- After the first `k`: the consistency check.
    rw [consistent, List.all_eq_true] at hcons
    have hfit := hcons sh hsh
    rw [fits, sameBytes_iff] at hfit
    rw [← hfit, getD_interpolateSharesAt _ _ _ hb]

/-- **Forgery detection.** Give `combine` the shares `chosen`, among which are `k` genuine
shares of one successful `split` with distinct indices (the list `G`), and at least one share
that is not the split's share at its own index. Then `combine` refuses. -/
theorem combine_detects_forgery {p : Params} {secret : List GF256} {rand : List Poly}
    {shares : List Share} (h : split p secret rand = .ok shares) (chosen G : List Share)
    (hG : ∀ g ∈ G, g ∈ chosen ∧ g ∈ shares) (hGnd : (G.map (·.x)).Nodup) (hGk : p.k ≤ G.length)
    (hforged : ∃ sh ∈ chosen, sh ≠ shareAt secret rand sh.x) :
    ∀ v, combine p.k chosen ≠ .ok v := by
  intro v hv
  obtain ⟨hkc, hnd, hlen, hcons⟩ := combine_ok_facts hv
  obtain ⟨⟨hrl, hrk⟩, _⟩ := split_eq h
  have hk2 := p.hk
  -- Genuine shares are the split's shares at their own index.
  have hgen : ∀ g ∈ G, g = shareAt secret rand g.x := by
    intro g hg
    obtain ⟨x, _, rfl⟩ := mem_split h (hG g hg).2
    rfl
  have hlenS : ∀ x, (shareAt secret rand x).ys.length = secret.length := by
    intro x; simp [shareAt, hrl]
  -- All given payloads have the secret's length.
  have hGne : G ≠ [] := by rintro rfl; simp at hGk; omega
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil G hGne
  have hL : (chosen.head?.map (·.ys.length)).getD 0 = secret.length := by
    rw [← hlen g0 (hG g0 hg0).1, hgen g0 hg0, hlenS]
  have hchosen_ne : chosen ≠ [] := List.ne_nil_of_mem (hG g0 hg0).1
  have hLb : ((chosen.take p.k).head?.map (·.ys.length)).getD 0 = secret.length := by
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hchosen_ne
    rw [hc] at hL ⊢
    obtain ⟨k', hk'⟩ : ∃ k', p.k = k' + 1 := ⟨p.k - 1, by omega⟩
    rw [hk']
    simpa using hL
  obtain ⟨sh, hsh, hne⟩ := hforged
  apply hne
  -- The forged share equals the genuine share at its index, byte by byte.
  obtain ⟨x, ys⟩ := sh
  simp only [shareAt, Share.mk.injEq, true_and]
  apply List.ext_getElem
  · rw [hlen _ hsh, hL]; simp [hrl]
  · intro b h1 h2
    have hb : b < secret.length := by simpa [hrl] using h2
    have hrb : b < rand.length := hrl ▸ hb
    -- The polynomials P (the split's) and Q (rebuilt from the first k shares).
    let base := chosen.take p.k
    let xsB := base.map (·.x)
    let ysB := base.map (·.ys.getD b 0)
    have hndB : xsB.Nodup := hnd.sublist ((List.take_sublist _ _).map _)
    have hbaseLen : base.length = p.k := by simp [base]; omega
    let Q := Lagrange.interpolate (range xsB.length) (fun j => xsB.getD j 0)
      (fun j => ysB.getD j 0)
    let P := toPoly (secret[b] :: rand[b])
    have honQ : ∀ s ∈ chosen, s.ys.getD b 0 = Q.eval s.x := by
      intro s hs
      rw [fits_all hnd hcons b (hLb ▸ hb) s hs, interpolateAt_eq_eval _ _ _ (by simp)]
    have honP : ∀ g ∈ G, g.ys.getD b 0 = P.eval g.x := by
      intro g hg
      rw [eval_toPoly, hgen g hg]
      exact shareAt_getD secret rand _ b hb hrl
    have hPQ : P = Q := by
      apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (G.map (·.x)).toFinset
      · rw [List.toFinset_card_of_nodup hGnd, List.length_map]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · refine lt_of_lt_of_le (degree_toPoly_lt _) ?_
          have := hrk _ (List.getElem_mem hrb)
          simp only [List.length_cons]
          exact_mod_cast (by omega : rand[b].length + 1 ≤ G.length)
        · refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ (injOn_getD xsB hndB)) ?_
          rw [card_range]
          simp only [xsB, List.length_map, hbaseLen]
          exact_mod_cast hGk
      · intro z hz
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        rw [← honP g hg, ← honQ g (hG g hg).1]
    have := honQ ⟨x, ys⟩ hsh
    rw [← hPQ, eval_toPoly] at this
    simp only [List.getElem_zipWith]
    rw [← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

end Shamir
end QedShare
