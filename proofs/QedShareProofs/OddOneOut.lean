import QedShareProofs.Forgery
import QedShareProofs.Cli
import QedShareCli.FastCombine

/-!
# The odd share out: `oddOneOut_names_bad`

When `combine` finds that the shares do not all fit together, the CLI tries leaving out one
share at a time (`oddOneOut`, [README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)).
This file proves that the hint is right in the case it is made for: **exactly one bad share**
among `k + 2` or more.

* `combine_eraseIdx_ok_iff` (Shamir level): if every share but the one at position `j` is a
  genuine share of one split (distinct indices), and the share at `j` is not the split's share
  at its own index, then leaving out position `i` makes `combine` accept **exactly when
  `i = j`**. Without the bad share, `k + 1` or more genuine shares are left (`combine_split`);
  without any other share, the bad one still sits among `k` or more genuine ones
  (`combine_detects_forgery`).
* `oddOneOut_names_bad` (CLI level): for shares written by `makeShares` (`qedshare split`), with
  one of them replaced by a record that has the index of a share of the split but a different
  payload, `oddOneOut` returns the label of that record.

With two or more bad shares nothing is proven (the hint can be missing or wrong), which is why
the CLI words it as a hint.
-/

namespace QedShare
namespace Shamir

/-- **Leave-one-out finds the bad share.** `shs` holds genuine shares of one successful `split`
(distinct indices) everywhere but at position `j`, where the share is not the split's share at
its own index; there are at least `k + 2` shares. Then `combine` accepts `shs` without position
`i` exactly when `i = j`. -/
theorem combine_eraseIdx_ok_iff {p : Params} {secret : List GF256} {rand : List Poly}
    {shares : List Share} (h : split p secret rand = .ok shares) (shs : List Share) (j : Nat)
    (hj : j < shs.length) (hgen : ∀ sh ∈ shs.eraseIdx j, sh ∈ shares)
    (hnd : ((shs.eraseIdx j).map (·.x)).Nodup)
    (hbad : shs[j] ≠ shareAt secret rand shs[j].x) (hm : p.k + 2 ≤ shs.length)
    (i : Nat) (hi : i < shs.length) :
    (∃ v, combine p.k (shs.eraseIdx i) = .ok v) ↔ i = j := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra hij
    -- The genuine shares other than `shs[i]`: at least `k` of them, all still present.
    have hndJ : (shs.eraseIdx j).Nodup := List.Nodup.of_map _ hnd
    let G := (shs.eraseIdx j).erase shs[i]
    have hiJ : shs[i] ∈ shs.eraseIdx j :=
      (List.mem_eraseIdx_iff_getElem).mpr ⟨i, hi, hij, rfl⟩
    have hGsub : G.Sublist (shs.eraseIdx j) := List.erase_sublist
    have hGlen : G.length = shs.length - 2 := by
      simp only [G]
      rw [List.length_erase_of_mem hiJ, List.length_eraseIdx_of_lt hj]
      omega
    refine combine_detects_forgery h (shs.eraseIdx i) G ?_ (hnd.sublist (hGsub.map _))
      (by omega) ⟨shs[j], ?_, hbad⟩ v hv
    · intro g hg
      have hgJ : g ∈ shs.eraseIdx j := hGsub.subset hg
      refine ⟨?_, hgen g hgJ⟩
      obtain ⟨i', hi', -, rfl⟩ := (List.mem_eraseIdx_iff_getElem).mp hgJ
      refine (List.mem_eraseIdx_iff_getElem).mpr ⟨i', hi', ?_, rfl⟩
      rintro rfl
      exact ((hndJ.mem_erase_iff).mp hg).1 rfl
    · exact (List.mem_eraseIdx_iff_getElem).mpr ⟨j, hj, fun e => hij e.symm, rfl⟩
  · rintro rfl
    exact ⟨secret, combine_split h hgen hnd (by rw [List.length_eraseIdx_of_lt hi]; omega)⟩

end Shamir

namespace Cli

open QedShare Shamir Encoding

/-- If, below `m`, `f` holds exactly at `j`, then filtering `0 … m − 1` by `f` leaves `[j]`. -/
theorem filter_range_eq_singleton (f : Nat → Bool) (m j : Nat) (hj : j < m)
    (hf : ∀ i < m, f i = true ↔ i = j) : (List.range m).filter f = [j] := by
  have hcongr : (List.range m).filter f = (List.range m).filter (· == j) := by
    apply List.filter_congr
    intro i hi
    have := hf i (List.mem_range.mp hi)
    by_cases hij : i = j
    · rw [this.mpr hij]; simp [hij]
    · have hfi : f i = false := by simpa using fun e => hij (this.mp e)
      simp [hij, hfi]
  rw [hcongr]
  have hnd : ((List.range m).filter (· == j)).Nodup := (List.nodup_range).filter _
  have hmem : ∀ a, a ∈ (List.range m).filter (· == j) ↔ a ∈ [j] := by
    intro a
    simp only [List.mem_filter, List.mem_range, beq_iff_eq, List.mem_singleton]
    constructor
    · exact fun e => e.2
    · rintro rfl; exact ⟨hj, rfl⟩
  have hperm := (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton j)).mpr hmem
  exact List.perm_singleton.mp hperm

/-- **The odd-share-out hint is right for one bad share.** Take the share strings `out` that
`makeShares` (what `qedshare split` runs) wrote, and labelled records `labelled` in which

* every record but the one at position `j` is what a string of `out` reads as, and these have
  distinct indices;
* the record at `j` has the index of a share of the split, but another payload (a changed,
  damaged or forged copy);
* there are `k + 2` or more records, and the work limit of `oddOneOut` is not reached.

Then `oddOneOut` returns the label of the record at position `j`. -/
theorem oddOneOut_names_bad {k n : Nat} {secret random sid : List UInt8} {form : ShareForm}
    {out : List String} (h : makeShares k n secret random sid form .v3 = .ok out)
    (labelled : List (String × ShareRecord)) (j : Nat) (hj : j < labelled.length)
    (hgen : ∀ lr ∈ labelled.eraseIdx j, ∃ s ∈ out, ∃ label, decodeShare label s = .ok lr.2)
    (hnd : ((labelled.eraseIdx j).map (·.2.share.x)).Nodup)
    (hbad : ∃ s ∈ out, ∃ label r, decodeShare label s = .ok r ∧
      r.share.x = labelled[j].2.share.x ∧ r.share.ys ≠ labelled[j].2.share.ys)
    (hm : k + 2 ≤ labelled.length)
    (hwork : labelled.length * labelled.length *
      (labelled.head?.map (·.2.share.ys.length)).getD 0 ≤ maxOddOneOutWork) :
    oddOneOut k .v3 labelled = some labelled[j].1 := by
  obtain ⟨p, hpk, hpn, hne, hmax, hw, key, G, rand, hG, hvalid, rfl⟩ := makeShares_eq h
  set E := Token.encode (secret.map GF256.mk) G key with hEdef
  let rec_ : GF256 → ShareRecord := fun x =>
    ⟨setIdOf sid, k.toUInt8, shareAt E rand x, .v3, ByteCoords.toBytes (Token.tokenAt G x)⟩
  have hk255 : k ≤ 255 := by have := p.hkn; have := p.hn; omega
  have hEl : E.length = secret.length + 16 * k + 32 := by
    simp [hEdef, Token.encode, Amd.length_encode, Token.length_coeffBytes, hG]
  -- Every string of `out` reads as the record at its index, whatever the label.
  have hdec : ∀ label x, x ∈ indices n →
      decodeShare label (encodeRecord form (rec_ x)) = .ok (rec_ x) := by
    intro label x hx
    have hlenx : (shareAt E rand x).ys.length = E.length := by simp [shareAt, hvalid.1]
    apply decodeShare_encodeRecord
    · show (ByteCoords.toBytes (Token.tokenAt G x)).length = 16
      rw [ByteCoords.length_toBytes, GF2_128.width]
    · show (shareAt E rand x).ys.length ≤ _
      rw [hlenx, hEl]
      simp only [tagBytes]
      omega
    · intro hf
      have hs := hw hf
      have hpos : 0 < secret.length := List.length_pos_iff.mpr hne
      show (shareAt E rand x).ys.length ≤ 255
      rw [hlenx, hEl]
      simp only [maxWordsSecretBytes, tagBytes] at hs
      omega
  have hread : ∀ s ∈ (indices n).map (fun x => encodeRecord form (rec_ x)), ∀ label r,
      decodeShare label s = .ok r → ∃ x ∈ indices n, r = rec_ x := by
    intro s hs label r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    rw [hdec label x hx] at hr
    exact ⟨x, hx, (Except.ok.inj hr).symm⟩
  have hsplit : split p E rand = .ok ((indices p.n).map (shareAt E rand)) := by
    unfold split; simp [hvalid]
  -- The records other than the one at `j` are records of the split.
  have hgen' : ∀ lr ∈ labelled.eraseIdx j, ∃ x ∈ indices n, lr.2 = rec_ x := by
    intro lr hlr
    obtain ⟨s, hs, label, hd⟩ := hgen lr hlr
    exact hread s hs label _ hd
  -- The Shamir-level statement, on the shares of the records.
  set shs := labelled.map (·.2.share) with hshs
  have hlen : shs.length = labelled.length := by simp [hshs]
  have hshsJ : ∀ i, shs.eraseIdx i = (labelled.eraseIdx i).map (·.2.share) := fun i =>
    eraseIdx_map' _ _ _
  have hiff : ∀ i, i < labelled.length →
      ((∃ v, combine k (shs.eraseIdx i) = .ok v) ↔ i = j) := by
    intro i hi
    rw [← hpk]
    apply combine_eraseIdx_ok_iff hsplit shs j (by omega)
    · intro sh hsh
      rw [hshsJ] at hsh
      obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hsh
      obtain ⟨x, hx, hxe⟩ := hgen' lr hlr
      rw [hxe, hpn]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [hshsJ, List.map_map]
      exact hnd
    · obtain ⟨s, hs, label, r, hd, hx, hys⟩ := hbad
      obtain ⟨x, -, rfl⟩ := hread s hs label r hd
      simp only [hshs, List.getElem_map]
      intro heq
      apply hys
      rw [heq, ← hx]
      rfl
    · omega
    · omega
  have hcombJ : combine k (shs.eraseIdx j) = .ok E := by
    rw [← hpk]
    apply combine_split hsplit
    · intro sh hsh
      rw [hshsJ] at hsh
      obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hsh
      obtain ⟨x, hx, hxe⟩ := hgen' lr hlr
      rw [hxe, hpn]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [hshsJ, List.map_map]
      exact hnd
    · rw [List.length_eraseIdx_of_lt (by omega)]
      omega
  -- Without the bad record, the tag and every token check out.
  have huntag : untagSecret .v3 k E (tokensOf ((labelled.eraseIdx j).map (·.2))) = some secret := by
    have hxs : ((labelled.eraseIdx j).map (·.2)).map (fun r => (r.share.x, r.token))
        = ((labelled.eraseIdx j).map (·.2.share.x)).zip
            (Token.tokens G ((labelled.eraseIdx j).map (·.2.share.x))) := by
      rw [Token.tokens, zip_map_self]
      simp only [List.map_map]
      apply List.map_congr_left
      intro lr hlr
      obtain ⟨x, -, hxe⟩ := hgen' lr hlr
      simp only [Function.comp_apply, hxe]
      rfl
    simp only [untagSecret, tokensOf]
    rw [hxs, hEdef, ← hG, Token.decode_encode]
    simp [List.map_map, Function.comp_def]
  unfold oddOneOut
  have hcond : (decide (labelled.length < k + 2) ||
      decide (labelled.length * labelled.length *
        (labelled.head?.map (·.2.share.ys.length)).getD 0 > maxOddOneOutWork)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [hcond, Bool.false_eq_true, ite_false]
  rw [filter_range_eq_singleton _ labelled.length j hj]
  · simp [hj]
  -- Leaving out position `i` passes exactly when `i = j`.
  · intro i hi
    have hrest : ((labelled.eraseIdx i).map (·.2)).map (·.share) = shs.eraseIdx i := by
      rw [hshsJ, List.map_map]; rfl
    rw [hrest]
    constructor
    · intro ht
      apply (hiff i hi).mp
      cases hc : combine k (shs.eraseIdx i) with
      | ok v => exact ⟨v, rfl⟩
      | error e => rw [hc] at ht; cases ht
    · rintro rfl
      rw [hcombJ]
      simp [huntag]

end Cli
end QedShare
