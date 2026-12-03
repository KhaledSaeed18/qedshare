import QedShareProofs.CombineSplit
import QedShareCli.Facts

/-!
# The CLI round trip: `recoverSecret_makeShares`

`makeShares` and `recoverSecret` are the pure functions behind `qedshare split` and
`qedshare combine` (`QedShareCli.Pipeline`). This file proves that they fit together: any `k` or
more distinct share strings that `split` wrote, hex or words, in any order, with any labels, give
back exactly the secret. The proof goes through every step the CLI takes: reading each share
(`decodeShare_encodeRecord`), the set id, threshold and format checks, `combine`
(`combine_split`), and the AMD tag and token check (`Token.decode_encode`).
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- Pairing every index with its value is zipping with the mapped list. -/
theorem zip_map_self {α β : Type} (f : α → β) (l : List α) :
    l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The CLI round trip.** If `makeShares` (what `qedshare split` runs) wrote the share strings
`out`, then `recoverSecret` (what `qedshare combine` runs) on any `k` or more distinct strings
from `out`, with any labels and in any order, returns exactly the secret. -/
theorem recoverSecret_makeShares {k n : Nat} {secret random sid : List UInt8} {form : ShareForm}
    {out : List String} (h : makeShares k n secret random sid form .v3 = .ok out)
    (inputs : List (String × String)) (hsub : ∀ q ∈ inputs, q.2 ∈ out)
    (hnd : (inputs.map (·.2)).Nodup) (hk : k ≤ inputs.length) :
    recoverSecret inputs = .ok secret := by
  obtain ⟨p, hpk, hpn, hne, hmax, hw, key, G, rand, hG, hvalid, rfl⟩ := makeShares_eq h
  set E := Token.encode (secret.map GF256.mk) G key with hEdef
  let rec_ : GF256 → ShareRecord := fun x =>
    ⟨setIdOf sid, k.toUInt8, shareAt E rand x, .v3, ByteCoords.toBytes (Token.tokenAt G x)⟩
  have hk255 : k ≤ 255 := by have := p.hkn; have := p.hn; omega
  have hk2 : 2 ≤ k := by have := p.hk; omega
  have hEl : E.length = secret.length + 16 * k + 32 := by
    simp [hEdef, Token.encode, Amd.length_encode, Token.length_coeffBytes, hG]
  -- Every given string is the encoding of the record at some index.
  have hrec : ∀ q ∈ inputs, ∃ x ∈ indices n, q.2 = encodeRecord form (rec_ x) := by
    intro q hq
    obtain ⟨x, hx, he⟩ := List.mem_map.mp (hsub q hq)
    exact ⟨x, hx, he.symm⟩
  have hdec : ∀ label x, x ∈ indices n →
      decodeShare label (encodeRecord form (rec_ x)) = .ok (rec_ x) := by
    intro label x hx
    apply decodeShare_encodeRecord
    · show (ByteCoords.toBytes (Token.tokenAt G x)).length = 16
      rw [ByteCoords.length_toBytes, GF2_128.width]
    · show (shareAt E rand x).ys.length ≤ _
      have : (shareAt E rand x).ys.length = E.length := by
        simp [shareAt, hvalid.1]
      rw [this, hEl]
      simp only [tagBytes]
      omega
    · intro hf
      have hs := hw hf
      have hpos : 0 < secret.length := List.length_pos_iff.mpr hne
      have : (shareAt E rand x).ys.length = E.length := by
        simp [shareAt, hvalid.1]
      show (shareAt E rand x).ys.length ≤ 255
      rw [this, hEl]
      simp only [maxWordsSecretBytes, tagBytes] at hs
      omega
  -- The record each given string decodes to.
  let dec : String × String → ShareRecord := fun q =>
    match decodeShare q.1 q.2 with
    | .ok r => r
    | .error _ => rec_ 0
  have hdecq : ∀ q ∈ inputs, decodeShare q.1 q.2 = .ok (dec q) ∧
      ∃ x ∈ indices n, dec q = rec_ x ∧ q.2 = encodeRecord form (rec_ x) := by
    intro q hq
    obtain ⟨x, hx, he⟩ := hrec q hq
    have h1 := hdec q.1 x hx
    rw [← he] at h1
    refine ⟨?_, x, hx, ?_, he⟩
    · simp only [dec, h1]
    · simp only [dec, h1]
  have hmapM : inputs.mapM (fun (x : String × String) => match x with
      | (label, s) => do pure (label, ← decodeShare label s))
      = .ok (inputs.map fun q => (q.1, dec q)) := by
    apply mapM_ok
    rintro ⟨label, s⟩ hq
    have := (hdecq _ hq).1
    simp only at this ⊢
    rw [this]
    rfl
  set records := inputs.map dec with hrecords
  have hrecs : (inputs.map fun q => (q.1, dec q)).map (·.2) = records := by
    simp [hrecords, List.map_map, Function.comp_def]
  have hfields : ∀ r ∈ records, r.setId = setIdOf sid ∧ r.k = k.toUInt8 ∧ r.fmt = .v3 := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨x, -, hx, -⟩ := (hdecq q hq).2
    rw [hx]
    exact ⟨rfl, rfl, rfl⟩
  have hrne : records ≠ [] := by
    intro h0
    have : records.length = inputs.length := by simp [hrecords]
    rw [h0] at this
    simp at this
    omega
  have hhead : records.head! ∈ records := by
    obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil hrne
    rw [hr]; simp
  have hall1 : (records.all fun x => x.setId == records.head!.setId) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro r hr; rw [(hfields r hr).1, (hfields _ hhead).1]
  have hall2 : (records.all fun x => x.k == records.head!.k) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro r hr; rw [(hfields r hr).2.1, (hfields _ hhead).2.1]
  have hall3 : (records.all fun x => x.fmt == records.head!.fmt) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro r hr; rw [(hfields r hr).2.2, (hfields _ hhead).2.2]
  have hkk : records.head!.k.toNat = k := by
    rw [(hfields _ hhead).2.1]
    exact UInt8.toNat_ofNat_of_lt' (by show k < 256; omega)
  have hfmt : records.head!.fmt = .v3 := (hfields _ hhead).2.2
  have hlen : records.length = inputs.length := by simp [hrecords]
  -- `combine` rebuilds `E`.
  have hcomb : combine k (records.map (·.share)) = .ok E := by
    have hsplit : split p E rand = .ok ((indices p.n).map (shareAt E rand)) := by
      unfold split; simp [hvalid]
    rw [← hpk]
    apply combine_split hsplit
    · intro sh hsh
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hsh
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      obtain ⟨x, hx, hxe, -⟩ := (hdecq q hq).2
      rw [hxe, hpn]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [hrecords, List.map_map, List.map_map]
      refine List.Nodup.map_on ?_ (List.Nodup.of_map _ hnd)
      intro q hq q' hq' hx
      obtain ⟨x, -, hxe, hs⟩ := (hdecq q hq).2
      obtain ⟨x', -, hxe', hs'⟩ := (hdecq q' hq').2
      simp only [Function.comp_apply, hxe, hxe'] at hx
      change x = x' at hx
      subst hx
      exact List.inj_on_of_nodup_map hnd hq hq' (hs.trans hs'.symm)
    · simp [hlen, hk, hpk]
  -- The tag and every token check out.
  have hxs : records.map (fun r => (r.share.x, r.token))
      = (records.map (·.share.x)).zip (Token.tokens G (records.map (·.share.x))) := by
    rw [Token.tokens, zip_map_self]
    simp only [hrecords, List.map_map]
    apply List.map_congr_left
    intro q hq
    obtain ⟨x, -, hxe, -⟩ := (hdecq q hq).2
    simp only [Function.comp_apply, hxe]
    rfl
  have huntag : untagSecret .v3 k E (tokensOf records) = some secret := by
    simp only [untagSecret, tokensOf]
    rw [hxs, hEdef, ← hG, Token.decode_encode]
    simp [List.map_map, Function.comp_def]
  unfold recoverSecret
  have hinp : inputs.isEmpty = false := by
    cases inputs with
    | nil => simp at hk; omega
    | cons _ _ => rfl
  simp only [hinp, Bool.false_eq_true, ite_false]
  rw [hmapM]
  have hnlt : ¬ records.length < k := by omega
  simp only [bind, Except.bind, hrecs, hall1, hall2, hall3, Bool.not_true, Bool.false_eq_true,
    ite_false, hkk, hnlt]
  rw [hcomb]
  simp only [hfmt, huntag]
  rfl

end QedShare.Cli
