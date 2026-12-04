import QedShareCli.Facts

/-!
# Share records with the payload as a byte array

The proven core keeps a share's payload as a `List GF256`, which costs 24 bytes of memory per
byte. `PackedRecord` is the same record with the payload as a `ByteArray` (1 byte per byte), and
`combinePacked` is `combine` reading the bytes straight from the arrays. `combinePacked_eq`
proves it returns exactly what `combine` returns on the shares of the packed records.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding Poly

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

/-- The record of a packed record. -/
def PackedRecord.record (p : PackedRecord) : ShareRecord := ⟨p.setId, p.k, p.share, p.fmt, p.token⟩

/-! ## `combinePacked = combine` -/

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

/-- Packing the record of a packed record gives it back. -/
theorem packRecord_record (p : PackedRecord) : packRecord p.record = p := by
  obtain ⟨setId, k, x, fmt, token, ⟨data⟩⟩ := p
  simp [packRecord, PackedRecord.record, PackedRecord.share, PackedRecord.ys, List.map_map,
    Function.comp_def]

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


end QedShare.Cli
