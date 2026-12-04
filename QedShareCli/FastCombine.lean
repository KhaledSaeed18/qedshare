import QedShareCli.FastDecode

/-!
# A memory-light `recoverSecret` for the executable

`recoverSecret` (in `Pipeline`) is written for the proofs: every share it reads keeps its payload
as a `List GF256`, and the text of a share is turned into lists of characters while it is read.
A list costs 24 bytes of memory per element, so a 1 MiB secret needed about 35 MB per share:
700 MB for 20 shares.

`recoverSecretBytes` reads each share straight into a `PackedRecord` (`decodePacked`), whose
payload is a `ByteArray` (1 byte per byte). The checks, the interpolation and the odd-share-out
hint then read the bytes from the arrays.

`recoverSecretBytes_eq` proves that it returns exactly what `recoverSecret` returns, for every
input. So everything proven about `recoverSecret` holds for what the executable runs.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding Poly

/-- `oddOneOut` on packed records (`oddOneOutPacked_eq`). -/
def oddOneOutPacked (k : Nat) (fmt : Fmt) (labelled : List (String × PackedRecord)) :
    Option String :=
  let m := labelled.length
  let len := (labelled.head?.map (·.2.payload.size)).getD 0
  if m < k + 2 || m * m * len > maxOddOneOutWork then none
  else
    let fitsWithout (i : Nat) : Bool :=
      let rest := (labelled.eraseIdx i).map (·.2)
      match combinePacked k rest with
      | .ok tagged => (untagSecret fmt k tagged (rest.map fun p => (p.x, p.token))).isSome
      | .error _ => false
    match (List.range m).filter fitsWithout with
    | [i] => labelled[i]?.map (·.1)
    | _ => none

/-- Rebuild the secret from labelled share strings, keeping each payload as a byte array.
Returns exactly what `recoverSecret` returns (`recoverSecretBytes_eq`). -/
def recoverSecretBytes (inputs : List (String × String)) : Except String (List UInt8) := do
  if inputs.isEmpty then throw "no shares given"
  let labelled ← inputs.mapM fun (label, s) => do pure (label, ← decodePacked label s)
  let packed := labelled.map (·.2)
  let first := packed.head!
  if !packed.all (·.setId == first.setId) then
    throw "the shares come from different splits (set ids differ)"
  if !packed.all (·.k == first.k) then
    throw "the shares disagree on the threshold"
  if !packed.all (·.fmt == first.fmt) then
    throw "the shares mix formats (qs1, qs2, qs3), so they are not from the same split"
  let k := first.k.toNat
  if packed.length < k then
    throw s!"this secret needs {k} shares, but only {packed.length} were given"
  match combinePacked k packed with
  | .error .inconsistent =>
    match oddOneOutPacked k first.fmt labelled with
    | some label =>
      throw s!"the shares do not all fit together: {label} is the odd one out (the other \
        {packed.length - 1} agree with each other), so it is probably wrong or forged"
    | none => throw (describeCombineError .inconsistent)
  | .error e => throw (describeCombineError e)
  | .ok tagged =>
    match untagSecret first.fmt k tagged (packed.map fun p => (p.x, p.token)) with
    | some secret => pure secret
    | none =>
      match first.fmt with
      | .v1 => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"
      | _ => throw "integrity check failed: the shares do not fit together \
          (a wrong, damaged or forged share?)"

/-- `verifyShares` with the memory-light `recoverSecretBytes` (`verifySharesBytes_eq`). -/
def verifySharesBytes (inputs : List (String × String)) : Except String String := do
  let secret ← recoverSecretBytes inputs
  pure (verifyReport inputs secret.length)

/-! ## `recoverSecretBytes = recoverSecret` -/

/-- Reading each share into a packed record gives the packed list of the records read. -/
theorem mapM_pack (inputs : List (String × String)) :
    inputs.mapM (fun (x : String × String) => match x with
        | (label, s) => do pure (label, ← decodePacked label s))
      = (inputs.mapM (fun (x : String × String) => match x with
        | (label, s) => do pure (label, ← decodeShare label s))).map
          (List.map fun (lr : String × ShareRecord) => (lr.1, packRecord lr.2)) := by
  rw [← mapM_map]
  congr 1
  funext ⟨label, s⟩
  simp only [decodePacked_eq]
  cases h : decodeShare label s <;> rfl

/-- Removing position `i` commutes with `map`. -/
theorem eraseIdx_map' {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i <;> simp [ih]

/-- `oddOneOutPacked` names the share `oddOneOut` names. -/
theorem oddOneOutPacked_eq (k : Nat) (fmt : Fmt) (labelled : List (String × ShareRecord)) :
    oddOneOutPacked k fmt (labelled.map fun lr => (lr.1, packRecord lr.2))
      = oddOneOut k fmt labelled := by
  have hlen : (((labelled.map fun lr => (lr.1, packRecord lr.2)).head?).map
        (·.2.payload.size)).getD 0 = (labelled.head?.map (·.2.share.ys.length)).getD 0 := by
    cases labelled <;> simp [size_payload, share_packRecord]
  have hrest : ∀ i, ((labelled.map fun lr => (lr.1, packRecord lr.2)).eraseIdx i).map (·.2)
      = ((labelled.eraseIdx i).map (·.2)).map packRecord := by
    intro i
    simp [eraseIdx_map', List.map_map, Function.comp_def]
  have hshare : ∀ rs : List ShareRecord, (rs.map packRecord).map (·.share) = rs.map (·.share) := by
    intro rs; simp [List.map_map, Function.comp_def, share_packRecord]
  have htok : ∀ rs : List ShareRecord,
      (rs.map packRecord).map (fun p => (p.x, p.token)) = tokensOf rs := by
    intro rs; simp [tokensOf, List.map_map, Function.comp_def, packRecord_fields]
  unfold oddOneOutPacked oddOneOut
  simp only [hlen, hrest, combinePacked_eq, hshare, htok, List.length_map, List.getElem?_map,
    Option.map_map, Function.comp_def]
  rfl

/-- **The memory-light path computes exactly `recoverSecret`.** For every input,
`recoverSecretBytes` returns what `recoverSecret` returns: the same secret, or the same error. -/
theorem recoverSecretBytes_eq (inputs : List (String × String)) :
    recoverSecretBytes inputs = recoverSecret inputs := by
  unfold recoverSecretBytes recoverSecret
  have hthrow : ∀ {β : Type} (m : String) (f : Unit → Except String β),
      ((throw m : Except String Unit) >>= f) = .error m := fun _ _ => rfl
  have hb : ∀ {β γ : Type} (a : β) (f : β → Except String γ),
      ((Except.ok a : Except String β) >>= f) = f a := fun _ _ => rfl
  by_cases h0 : inputs.isEmpty = true
  · simp only [h0, ↓reduceIte, hthrow]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [mapM_pack]
  cases hm : inputs.mapM (fun (x : String × String) => match x with
      | (label, s) => do pure (label, ← decodeShare label s)) with
  | error e => rfl
  | ok labelled =>
    have hlen := (mapM_ok_zip _ _ _ hm).1
    simp only [Except.map]
    rw [hb, hb]
    have hne : labelled ≠ [] := by
      rintro rfl
      exact h0 (List.isEmpty_iff_length_eq_zero.mpr hlen.symm)
    have hP : (labelled.map fun (lr : String × ShareRecord) => (lr.1, packRecord lr.2)).map (·.2)
        = (labelled.map (·.2)).map packRecord := by
      simp [List.map_map, Function.comp_def]
    rw [hP, oddOneOutPacked_eq]
    generalize hrec : labelled.map (·.2) = records
    have hrne : records ≠ [] := by
      subst hrec; simpa using hne
    have hhead : (records.map packRecord).head! = packRecord records.head! := by
      cases records with
      | nil => exact absurd rfl hrne
      | cons r rs => rfl
    have hshare : (records.map packRecord).map (·.share) = records.map (·.share) := by
      simp [List.map_map, Function.comp_def, share_packRecord]
    have htok : (records.map packRecord).map (fun p => (p.x, p.token)) = tokensOf records := by
      simp [tokensOf, List.map_map, Function.comp_def, packRecord_fields]
    simp only [hhead, combinePacked_eq, hshare, htok, List.length_map, List.all_map,
      Function.comp_def, packRecord_fields]
    rfl

/-- `verifySharesBytes` returns exactly what `verifyShares` returns. -/
theorem verifySharesBytes_eq (inputs : List (String × String)) :
    verifySharesBytes inputs = verifyShares inputs := by
  rw [verifySharesBytes, verifyShares, recoverSecretBytes_eq]

end QedShare.Cli
