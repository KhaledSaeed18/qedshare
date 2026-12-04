import QedShareCli.FastDecode

/-!
# `info` and `convert` on byte arrays

`describeShares` and `convertShares` (in `Pipeline`) read every share with `decodeShare`, whose
payload is a list (24 bytes per payload byte). Neither needs it: `info` only reports the
payload's length, and `convert` writes the payload back out.

`describeSharesBytes` and `convertSharesBytes` read the shares with `decodePackedForm` instead.
`convertSharesBytes` returns the UTF-8 bytes of each converted share. Both are proven to return
exactly what the list versions return (`describeSharesBytes_eq`, `convertSharesBytes_eq`).
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- What `info` reads from a packed record (`infoOf`, without the payload list). -/
def infoPacked (p : PackedRecord) : ShareInfo := ⟨p.fmt, p.k, p.x, p.setId, p.payload.size⟩

/-- What `info` needs from one share: whether it is in the hex form, and what was read from it
(or the error). The payload is not kept. -/
def infoOfText (label s : String) : Bool × Except String ShareInfo :=
  let d := decodePackedForm label s
  (d.1, d.2.map infoPacked)

/-- `describeShares` on shares that were already read with `infoOfText`. -/
def describeDecoded (decoded : List (String × Bool × Except String ShareInfo)) :
    Except String (List String × Bool) := do
  if decoded.isEmpty then throw "no shares given"
  pure (describeInfos decoded)

/-- `describeShares`, reading the shares into byte arrays (`describeSharesBytes_eq`). -/
def describeSharesBytes (inputs : List (String × String)) :
    Except String (List String × Bool) :=
  describeDecoded (inputs.map fun x => (x.1, infoOfText x.1 x.2))

/-- `convertShares` on byte arrays: the UTF-8 bytes of each share in the given form
(`convertSharesBytes_eq`). -/
def convertSharesBytes (form : ShareForm) (inputs : List (String × String)) :
    Except String (List ByteArray) := do
  if inputs.isEmpty then throw "no shares given"
  inputs.mapM fun (label, s) => do
    let p ← decodePacked label s
    if form == .words && p.payload.size > 255 then
      throw s!"{label}: this share is too long for words (its secret is over \
        {maxWordsSecretBytes p.k.toNat p.fmt} bytes); keep it in hex"
    pure (match form with
      | .hex => encodePacked p (checksumPacked p)
      -- At most 255 payload bytes here, so the list of the record is small.
      | .words => (Mnemonic.encode p.record).toUTF8)

/-! ## Equality with the list versions -/

/-- Unpacking a packed record gives the record back. -/
theorem record_packRecord (r : ShareRecord) : (packRecord r).record = r := by
  obtain ⟨setId, k, ⟨x, ys⟩, fmt, token⟩ := r
  simp [packRecord, PackedRecord.record, PackedRecord.share, PackedRecord.ys, List.map_map,
    Function.comp_def]

/-- What `info` reads is the same from the packed record. -/
theorem infoPacked_packRecord (r : ShareRecord) : infoPacked (packRecord r) = infoOf r := by
  simp [infoPacked, infoOf, packRecord, ByteArray.size]

/-- **`describeSharesBytes` computes exactly `describeShares`.** For every list of labelled
share strings, `info` on byte arrays returns the same lines and the same flag, or the same
error. -/
theorem describeSharesBytes_eq (inputs : List (String × String)) :
    describeSharesBytes inputs = describeShares inputs := by
  have h : (inputs.map fun (x : String × String) => (x.1, infoOfText x.1 x.2))
      = inputs.map fun (x : String × String) =>
        (x.1, looksHex (trimWs x.2), (decodeShare x.1 x.2).map infoOf) := by
    apply List.map_congr_left
    intro ⟨label, s⟩ _
    simp only [infoOfText, decodePackedForm_eq]
    cases decodeShare label s with
    | error e => rfl
    | ok r => simp [Except.map, infoPacked_packRecord]
  unfold describeSharesBytes describeDecoded describeShares
  rw [h]
  simp only [List.isEmpty_map]

/-- The UTF-8 bytes of a hex share, written from the packed record. -/
theorem encodePacked_packRecord (r : ShareRecord) :
    encodePacked (packRecord r) (checksumPacked (packRecord r)) = (encode r).toUTF8 := by
  rw [encodePacked_eq, checksumPacked_eq, record_packRecord, encodeCharsCrc_checksum, encode,
    String.toUTF8_eq_toByteArray, String.toByteArray_ofList]

/-- **`convertSharesBytes` computes exactly `convertShares`.** For every form and list of
labelled share strings, `convert` on byte arrays returns the UTF-8 bytes of the shares
`convertShares` returns, or the same error. -/
theorem convertSharesBytes_eq (form : ShareForm) (inputs : List (String × String)) :
    convertSharesBytes form inputs
      = (convertShares form inputs).map (List.map String.toUTF8) := by
  unfold convertSharesBytes convertShares
  by_cases he : inputs.isEmpty
  · simp only [he, ↓reduceIte]; rfl
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  have hf : (fun (x : String × String) => do
        let p ← decodePacked x.1 x.2
        if form == .words && p.payload.size > 255 then
          throw s!"{x.1}: this share is too long for words (its secret is over \
            {maxWordsSecretBytes p.k.toNat p.fmt} bytes); keep it in hex"
        pure (match form with
          | .hex => encodePacked p (checksumPacked p)
          | .words => (Mnemonic.encode p.record).toUTF8))
      = fun (x : String × String) => (do
        let r ← decodeShare x.1 x.2
        if form == .words && r.share.ys.length > 255 then
          throw s!"{x.1}: this share is too long for words (its secret is over \
            {maxWordsSecretBytes r.k.toNat r.fmt} bytes); keep it in hex"
        pure (encodeRecord form r) : Except String String).map String.toUTF8 := by
    funext ⟨label, s⟩
    simp only [decodePacked_eq]
    cases decodeShare label s with
    | error e => rfl
    | ok r =>
      have hsize : (packRecord r).payload.size = r.share.ys.length := by
        simp [packRecord, ByteArray.size]
      by_cases hc : (form == .words && decide (r.share.ys.length > 255)) = true
      · simp only [bind, Except.bind, Except.map, hsize, hc, ↓reduceIte]; rfl
      · simp only [bind, Except.bind, Except.map, hsize, hc, pure, Except.pure]
        cases form
        · exact congrArg Except.ok (encodePacked_packRecord r)
        · simp only [record_packRecord]; rfl
  exact (congrArg (fun f => inputs.mapM f) hf).trans (mapM_map _ _ _)

end QedShare.Cli
