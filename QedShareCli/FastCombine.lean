import QedShareCli.AsciiDecode
import QedShareCli.FastUntag

/-!
# A memory-light `recoverSecret` for the executable

`recoverSecret` (in `Pipeline`) is written for the proofs: every share it reads keeps its payload
as a `List GF256`, and the text of a share is turned into lists of characters while it is read.
A list costs 24 bytes of memory per element, so a 1 MiB secret needed about 35 MB per share:
700 MB for 20 shares.

`recoverSecretBytes` reads each share straight into a `PackedRecord` (`decodePacked`), whose
payload is a `ByteArray` (1 byte per byte). The checks, the interpolation (`combineBytes`), the
tag and token check (`untagBytes`) and the odd-share-out hint all work on byte arrays, and the
secret is returned as a byte array. Nothing as long as the secret is ever a list.

`recoverSecretBytes_eq` proves that it returns exactly what `recoverSecret` returns, for every
input: the same secret (as a byte array), or the same error. So everything proven about
`recoverSecret` holds for what the executable runs.

`recoverSecretBytes` is `recoverPacked` on the shares read by `decodePacked`. The executable
calls `recoverPacked` on shares it has read that way file by file, so the text of a share is
released as soon as it is read, before the next file is opened.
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
      match combineBytes k rest with
      | .ok tagged => (untagBytes fmt k tagged (rest.map fun p => (p.x, p.token))).isSome
      | .error _ => false
    match (List.range m).filter fitsWithout with
    | [i] => labelled[i]?.map (·.1)
    | _ => none

/-- Rebuild the secret from labelled shares that were already read (each a packed record, or the
error from reading it), on byte arrays throughout. The first share that could not be read is
the error. -/
def recoverPacked (decoded : List (String × Except String PackedRecord)) :
    Except String ByteArray := do
  if decoded.isEmpty then throw "no shares given"
  let labelled ← decoded.mapM fun (label, d) => do pure (label, ← d)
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
  match combineBytes k packed with
  | .error .inconsistent =>
    match oddOneOutPacked k first.fmt labelled with
    | some label =>
      throw s!"the shares do not all fit together: {label} is the odd one out (the other \
        {packed.length - 1} agree with each other), so it is probably wrong or forged"
    | none => throw (describeCombineError .inconsistent)
  | .error e => throw (describeCombineError e)
  | .ok tagged =>
    match untagBytes first.fmt k tagged (packed.map fun p => (p.x, p.token)) with
    | some secret => pure secret
    | none =>
      match first.fmt with
      | .v1 => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"
      | _ => throw "integrity check failed: the shares do not fit together \
          (a wrong, damaged or forged share?)"

/-- Read labelled share strings into packed records (`decodePacked`). -/
def decodeAll (inputs : List (String × String)) : List (String × Except String PackedRecord) :=
  inputs.map fun x => (x.1, decodePacked x.1 x.2)

/-- Rebuild the secret from labelled share strings, on byte arrays throughout.
Returns exactly what `recoverSecret` returns, as a byte array (`recoverSecretBytes_eq`). -/
def recoverSecretBytes (inputs : List (String × String)) : Except String ByteArray :=
  recoverPacked (decodeAll inputs)

/-- `verifyShares` on shares that were already read (`verifyPacked_decodeAll`). -/
def verifyPacked (decoded : List (String × Except String PackedRecord)) : Except String String := do
  let secret ← recoverPacked decoded
  let weak : Bool := match decoded with
    | (_, d) :: _ =>
      match d with
      | .ok p => p.fmt == .v1 && decoded.length ≤ p.k.toNat
      | .error _ => false
    | [] => false
  pure (verifyMessage decoded.length secret.size weak)

/-- `verifyReport`, reading the first share with `decodePacked` (`verifyReportBytes_eq`). -/
def verifyReportBytes (inputs : List (String × String)) (secretLen : Nat) : String :=
  let weak : Bool := match inputs with
    | (label, s) :: _ =>
      match decodePacked label s with
      | .ok p => p.fmt == .v1 && inputs.length ≤ p.k.toNat
      | .error _ => false
    | [] => false
  verifyMessage inputs.length secretLen weak

/-- `verifyShares` with the memory-light `recoverSecretBytes` (`verifySharesBytes_eq`). -/
def verifySharesBytes (inputs : List (String × String)) : Except String String := do
  let secret ← recoverSecretBytes inputs
  pure (verifyReportBytes inputs secret.size)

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
  have hfit : ∀ rs : List ShareRecord,
      (match combineBytes k (rs.map packRecord) with
        | .ok tagged => (untagBytes fmt k tagged
            ((rs.map packRecord).map fun p => (p.x, p.token))).isSome
        | .error _ => false)
      = (match combine k (rs.map (·.share)) with
        | .ok tagged => (untagSecret fmt k tagged (tokensOf rs)).isSome
        | .error _ => false) := by
    intro rs
    rw [combineBytes_eq, combinePacked_eq, hshare, htok]
    cases combine k (rs.map (·.share)) with
    | error e => rfl
    | ok tagged => simp [Except.map, untagBytes_eq, toList_packBytes]
  unfold oddOneOutPacked oddOneOut
  simp only [hlen, hrest, hfit, List.length_map, List.getElem?_map, Option.map_map,
    Function.comp_def]
  rfl

/-- Reading the shares first and then taking the first error is reading them one by one. -/
theorem mapM_decodeAll (inputs : List (String × String)) :
    (decodeAll inputs).mapM (fun (x : String × Except String PackedRecord) => match x with
        | (label, d) => do pure (label, ← d))
      = inputs.mapM (fun (x : String × String) => match x with
        | (label, s) => do pure (label, ← decodePacked label s)) := by
  induction inputs with
  | nil => rfl
  | cons a l ih =>
    rw [decodeAll] at ih ⊢
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]

/-- **The memory-light path computes exactly `recoverSecret`.** For every input,
`recoverSecretBytes` returns what `recoverSecret` returns: the same secret, as a byte array, or
the same error. -/
theorem recoverSecretBytes_eq (inputs : List (String × String)) :
    recoverSecretBytes inputs = (recoverSecret inputs).map List.toByteArray := by
  unfold recoverSecretBytes recoverPacked recoverSecret
  rw [mapM_decodeAll, show (decodeAll inputs).isEmpty = inputs.isEmpty by simp [decodeAll]]
  have hthrow : ∀ {β : Type} (m : String) (f : Unit → Except String β),
      ((throw m : Except String Unit) >>= f) = .error m := fun _ _ => rfl
  have hb : ∀ {β γ : Type} (a : β) (f : β → Except String γ),
      ((Except.ok a : Except String β) >>= f) = f a := fun _ _ => rfl
  by_cases h0 : inputs.isEmpty = true
  · simp only [h0, ↓reduceIte, hthrow]; rfl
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
    simp only [hhead, combineBytes_eq, combinePacked_eq, hshare, htok, List.length_map,
      List.all_map, Function.comp_def, packRecord_fields]
    by_cases h1 : (records.all fun x => x.setId == records.head!.setId) = true
    case neg => simp only [h1, Bool.not_false, ↓reduceIte, hthrow]
    by_cases h2 : (records.all fun x => x.k == records.head!.k) = true
    case neg =>
      simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hthrow]
    by_cases h3 : (records.all fun x => x.fmt == records.head!.fmt) = true
    case neg =>
      simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hthrow]
    by_cases h4 : records.length < records.head!.k.toNat
    · simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hthrow]
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : combine records.head!.k.toNat (records.map (·.share)) with
    | error e =>
      cases e
      case inconsistent =>
        simp only [Except.map]
        cases oddOneOut records.head!.k.toNat records.head!.fmt labelled <;> rfl
      all_goals rfl
    | ok tagged =>
      simp only [Except.map, untagBytes_eq, toList_packBytes]
      cases hu : untagSecret records.head!.fmt records.head!.k.toNat tagged (tokensOf records) with
      | some secret => rfl
      | none =>
        simp only [Option.map]
        generalize records.head!.fmt = f
        cases f <;> rfl

/-- `verifyReportBytes` is `verifyReport`. -/
theorem verifyReportBytes_eq (inputs : List (String × String)) (secretLen : Nat) :
    verifyReportBytes inputs secretLen = verifyReport inputs secretLen := by
  unfold verifyReportBytes verifyReport
  cases inputs with
  | nil => rfl
  | cons a rest =>
    obtain ⟨label, s⟩ := a
    simp only [decodePacked_eq]
    cases decodeShare label s <;> rfl

/-- `verifySharesBytes` returns exactly what `verifyShares` returns. -/
theorem verifySharesBytes_eq (inputs : List (String × String)) :
    verifySharesBytes inputs = verifyShares inputs := by
  rw [verifySharesBytes, verifyShares, recoverSecretBytes_eq]
  cases recoverSecret inputs with
  | error e => rfl
  | ok secret =>
    show Except.ok (verifyReportBytes inputs secret.toByteArray.size) = Except.ok _
    rw [List.size_toByteArray, verifyReportBytes_eq]

/-- **`verifyPacked` on the shares as read is `verifyShares`.** -/
theorem verifyPacked_decodeAll (inputs : List (String × String)) :
    verifyPacked (decodeAll inputs) = verifyShares inputs := by
  rw [← verifySharesBytes_eq, verifySharesBytes]
  unfold verifyPacked
  show (recoverSecretBytes inputs >>= _) = _
  cases recoverSecretBytes inputs with
  | error e => rfl
  | ok secret =>
    cases inputs with
    | nil => rfl
    | cons a rest =>
      obtain ⟨label, s⟩ := a
      simp only [bind, Except.bind, pure, Except.pure, verifyReportBytes, decodeAll,
        List.map_cons, List.length_cons, List.length_map]

end QedShare.Cli
