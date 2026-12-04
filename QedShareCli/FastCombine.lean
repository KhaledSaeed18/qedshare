import QedShareCli.Facts

/-!
# A memory-light `recoverSecret` for the executable

`recoverSecret` (in `Pipeline`) is written for the proofs: every share it reads keeps its payload
as a `List GF256`. A list costs 24 bytes of memory per element, and the fast interpolation adds an
array of 8 bytes per element, so a 1 MiB secret needed about 35 MB per share: 700 MB for 20
shares.

`recoverSecretBytes` reads the shares with the same reader (`decodeShare`), one at a time, and
packs each payload into a `ByteArray` (1 byte per byte) before reading the next one. The checks
and the interpolation then read the bytes straight from the arrays.

`recoverSecretBytes_eq` proves that it returns exactly what `recoverSecret` returns, for every
input. So everything proven about `recoverSecret` holds for what the executable runs.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding Poly

/-- A share record with its payload as a byte array. -/
structure PackedRecord where
  /-- Random identifier shared by all shares of one split. -/
  setId : UInt32
  /-- The threshold of the split. -/
  k : UInt8
  /-- The share index. -/
  x : GF256
  /-- The format version. -/
  fmt : Fmt
  /-- The share's token. -/
  token : List GF256
  /-- The share's payload, one byte per field element. -/
  payload : ByteArray
  deriving Inhabited

/-- Pack a record: the same fields, with the payload as a byte array. -/
def packRecord (r : ShareRecord) : PackedRecord :=
  ⟨r.setId, r.k, r.share.x, r.fmt, r.token, ByteArray.mk (r.share.ys.map (·.val)).toArray⟩

/-- The payload of a packed record, as the list the core works on. -/
def PackedRecord.ys (p : PackedRecord) : List GF256 := p.payload.data.toList.map GF256.mk

/-- The share of a packed record. -/
def PackedRecord.share (p : PackedRecord) : Share := ⟨p.x, p.ys⟩

/-- Byte `b` of every position of the payloads, weighted by `ws`: the interpolation of
`interpolateShares` and `interpolateSharesAt`, reading the bytes from the arrays. -/
def interpolatePacked (ws : List GF256) (ps : List PackedRecord) : List GF256 :=
  let len := (ps.head?.map (·.payload.size)).getD 0
  (List.range len).map fun b => dot ws (ps.map fun p => ⟨p.payload.get! b⟩)

/-- `combine` on packed records: the same checks in the same order, and the same result
(`combinePacked_eq`). -/
def combinePacked (k : Nat) (ps : List PackedRecord) : Except CombineError (List GF256) :=
  if ps.length < k then .error .tooFewShares
  else if ps.any (·.x == 0) then .error .zeroIndex
  else if !(ps.map (·.x)).Nodup then .error .duplicateIndex
  else if !ps.all (·.payload.size == (ps.head?.map (·.payload.size)).getD 0) then
    .error .lengthMismatch
  else if !(ps.drop k).all (fun p => sameBytes
      (interpolatePacked (lagrangeWeightsAt p.x ((ps.take k).map (·.x))) (ps.take k)) p.ys) then
    .error .inconsistent
  else .ok (interpolatePacked (lagrangeWeights (ps.map (·.x))) ps)

/-- `recoverSecret` on packed records. `fallback` is what to run when the shares do not fit
together and the odd share out may be named (`oddOneOut`): `recoverSecretBytes` passes
`recoverSecret` itself there, which only runs for inputs small enough for that hint. (It is a
function of `Unit` so that it is not computed unless it is needed.) -/
def recoverPacked (fallback : Unit → Except String (List UInt8)) (inputs : List (String × String)) :
    Except String (List UInt8) := do
  if inputs.isEmpty then throw "no shares given"
  let packed ← inputs.mapM fun (label, s) => do pure (packRecord (← decodeShare label s))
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
    let len := (packed.head?.map (·.payload.size)).getD 0
    if packed.length < k + 2 || packed.length * packed.length * len > maxOddOneOutWork then
      throw (describeCombineError .inconsistent)
    else fallback ()
  | .error e => throw (describeCombineError e)
  | .ok tagged =>
    match untagSecret first.fmt k tagged (packed.map fun p => (p.x, p.token)) with
    | some secret => pure secret
    | none =>
      match first.fmt with
      | .v1 => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"
      | _ => throw "integrity check failed: the shares do not fit together \
          (a wrong, damaged or forged share?)"

/-- Rebuild the secret from labelled share strings, keeping each payload as a byte array.
Returns exactly what `recoverSecret` returns (`recoverSecretBytes_eq`). -/
def recoverSecretBytes (inputs : List (String × String)) : Except String (List UInt8) :=
  recoverPacked (fun _ => recoverSecret inputs) inputs

/-- `verifyShares` with the memory-light `recoverSecretBytes` (`verifySharesBytes_eq`). -/
def verifySharesBytes (inputs : List (String × String)) : Except String String := do
  let secret ← recoverSecretBytes inputs
  pure (verifyReport inputs secret.length)

/-! ## `recoverSecretBytes = recoverSecret` -/

/-- Unpacking a packed record gives back the record's share. -/
theorem share_packRecord (r : ShareRecord) : (packRecord r).share = r.share := by
  simp [packRecord, PackedRecord.share, PackedRecord.ys, List.map_map, Function.comp_def]

/-- The packed payload has one byte per field element. -/
theorem size_payload (p : PackedRecord) : p.payload.size = p.share.ys.length := by
  simp [PackedRecord.share, PackedRecord.ys]

/-- Reading byte `b` of the array is reading position `b` of the payload list (`0` past the
end, in both). -/
theorem get!_payload (p : PackedRecord) (b : Nat) :
    (⟨p.payload.get! b⟩ : GF256) = p.share.ys.getD b 0 := by
  simp only [PackedRecord.share, PackedRecord.ys]
  cases p.payload with
  | mk data =>
    by_cases h : b < data.size
    · simp [ByteArray.get!, h]
    · simp [ByteArray.get!, h]
      rfl

/-- `interpolatePacked` with the weights at `0` is `interpolateShares`. -/
theorem interpolatePacked_eq (ps : List PackedRecord) :
    interpolatePacked (lagrangeWeights (ps.map (·.x))) ps
      = interpolateShares (ps.map (·.share)) := by
  cases ps <;>
    simp [interpolatePacked, interpolateShares, List.map_map, Function.comp_def, get!_payload,
      size_payload, PackedRecord.share]

/-- `interpolatePacked` with the weights at `z` is `interpolateSharesAt z`. -/
theorem interpolatePackedAt_eq (z : GF256) (ps : List PackedRecord) :
    interpolatePacked (lagrangeWeightsAt z (ps.map (·.x))) ps
      = interpolateSharesAt z (ps.map (·.share)) := by
  cases ps <;>
    simp [interpolatePacked, interpolateSharesAt, List.map_map, Function.comp_def, get!_payload,
      size_payload, PackedRecord.share]

/-- `combinePacked` is `combine` on the shares of the packed records. -/
theorem combinePacked_eq (k : Nat) (ps : List PackedRecord) :
    combinePacked k ps = combine k (ps.map (·.share)) := by
  have hx : (ps.map (·.share)).map (·.x) = ps.map (·.x) := by
    simp [List.map_map, Function.comp_def, PackedRecord.share]
  have hlen : (ps.map (·.share)).all
        (·.ys.length == (((ps.map (·.share)).head?).map (·.ys.length)).getD 0)
      = ps.all (·.payload.size == (ps.head?.map (·.payload.size)).getD 0) := by
    cases ps <;> simp [size_payload, List.all_map, Function.comp_def]
  have hcons : consistent k (ps.map (·.share))
      = (ps.drop k).all (fun p => sameBytes
          (interpolatePacked (lagrangeWeightsAt p.x ((ps.take k).map (·.x))) (ps.take k)) p.ys) := by
    simp only [consistent, ← List.map_drop, ← List.map_take, List.all_map,
      interpolatePackedAt_eq]
    rfl
  have hany : (ps.map (·.share)).any (·.x == 0) = ps.any (·.x == 0) := by
    simp [List.any_map, Function.comp_def, PackedRecord.share]
  unfold combinePacked combine
  rw [hx, hlen, hcons, hany, interpolatePacked_eq, List.length_map]

/-- The plain fields of a packed record are the record's. -/
theorem packRecord_fields (r : ShareRecord) :
    (packRecord r).setId = r.setId ∧ (packRecord r).k = r.k ∧ (packRecord r).fmt = r.fmt ∧
      (packRecord r).x = r.share.x ∧ (packRecord r).token = r.token :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `mapM` in `Except` of a function followed by a map is `mapM` of the function, then the map
on every result. -/
theorem mapM_map {α β γ ε : Type} (f : α → Except ε β) (g : β → γ) (l : List α) :
    l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases f a with
    | error e => rfl
    | ok b => cases l.mapM f <;> rfl

/-- Packing each record as it is read gives the packed list of the records read. -/
theorem mapM_pack (inputs : List (String × String)) :
    inputs.mapM (fun (x : String × String) => match x with
        | (label, s) => do pure (packRecord (← decodeShare label s)))
      = (inputs.mapM (fun (x : String × String) => match x with
        | (label, s) => do pure (label, ← decodeShare label s))).map
          (List.map fun (lr : String × ShareRecord) => packRecord lr.2) := by
  rw [← mapM_map]
  congr 1
  funext ⟨label, s⟩
  cases h : decodeShare label s <;> simp only [h] <;> rfl

/-- `oddOneOut` names no share when there are fewer than `k + 2` shares or the work is over the
limit. -/
theorem oddOneOut_none (k : Nat) (fmt : Fmt) (labelled : List (String × ShareRecord))
    (h : (labelled.length < k + 2 || labelled.length * labelled.length *
      ((labelled.head?.map (·.2.share.ys.length)).getD 0) > maxOddOneOutWork) = true) :
    oddOneOut k fmt labelled = none := by
  unfold oddOneOut
  simp only [h, ↓reduceIte]

/-- `recoverPacked` returns what `recoverSecret` returns, or it returned the fallback. -/
theorem recoverPacked_eq (fb : Unit → Except String (List UInt8))
    (inputs : List (String × String)) :
    recoverPacked fb inputs = recoverSecret inputs ∨ recoverPacked fb inputs = fb () := by
  unfold recoverPacked recoverSecret
  have hthrow : ∀ {β : Type} (m : String) (f : Unit → Except String β),
      ((throw m : Except String Unit) >>= f) = .error m := fun _ _ => rfl
  have hb : ∀ {β γ : Type} (a : β) (f : β → Except String γ),
      ((Except.ok a : Except String β) >>= f) = f a := fun _ _ => rfl
  by_cases h0 : inputs.isEmpty = true
  · left; simp only [h0, ↓reduceIte, hthrow]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [mapM_pack]
  cases hm : inputs.mapM (fun (x : String × String) => match x with
      | (label, s) => do pure (label, ← decodeShare label s)) with
  | error e => left; rfl
  | ok labelled =>
    have hlen := (mapM_ok_zip _ _ _ hm).1
    simp only [Except.map]
    rw [hb, hb]
    have hne : labelled ≠ [] := by
      rintro rfl
      exact h0 (List.isEmpty_iff_length_eq_zero.mpr hlen.symm)
    have hP : labelled.map (fun (lr : String × ShareRecord) => packRecord lr.2)
        = (labelled.map (·.2)).map packRecord := by
      simp [List.map_map, Function.comp_def]
    have hsize : ((((labelled.map (·.2)).map packRecord).head?).map (·.payload.size)).getD 0
        = (labelled.head?.map (·.2.share.ys.length)).getD 0 := by
      cases labelled <;> simp [size_payload, share_packRecord]
    rw [hP, hsize]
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
    have hll : labelled.length = records.length := by rw [← hrec, List.length_map]
    by_cases h1 : (records.all fun x => x.setId == records.head!.setId) = true
    case neg => left; simp only [h1, Bool.not_false, ↓reduceIte, hthrow]
    by_cases h2 : (records.all fun x => x.k == records.head!.k) = true
    case neg =>
      left; simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hthrow]
    by_cases h3 : (records.all fun x => x.fmt == records.head!.fmt) = true
    case neg =>
      left; simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        hthrow]
    by_cases h4 : records.length < records.head!.k.toNat
    · left; simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hthrow]
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : combine records.head!.k.toNat (records.map (·.share)) with
    | ok tagged => left; rfl
    | error e =>
      cases e
      case inconsistent =>
        simp only
        by_cases hg : (decide (records.length < records.head!.k.toNat + 2) ||
            decide (records.length * records.length *
              (Option.map (fun x => x.snd.share.ys.length) labelled.head?).getD 0 >
                maxOddOneOutWork)) = true
        · left
          rw [oddOneOut_none _ _ _ (by rw [hll]; exact hg)]
          simp only [hg, ↓reduceIte]
        · right
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
      all_goals left; rfl

/-- **The memory-light path computes exactly `recoverSecret`.** For every input,
`recoverSecretBytes` returns what `recoverSecret` returns: the same secret, or the same error. -/
theorem recoverSecretBytes_eq (inputs : List (String × String)) :
    recoverSecretBytes inputs = recoverSecret inputs := by
  rcases recoverPacked_eq (fun _ => recoverSecret inputs) inputs with h | h <;> exact h

/-- `verifySharesBytes` returns exactly what `verifyShares` returns. -/
theorem verifySharesBytes_eq (inputs : List (String × String)) :
    verifySharesBytes inputs = verifyShares inputs := by
  rw [verifySharesBytes, verifyShares, recoverSecretBytes_eq]

end QedShare.Cli
