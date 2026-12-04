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

/-- Unpacking a packed record gives the record back. -/
theorem record_packRecord (r : ShareRecord) : (packRecord r).record = r := by
  obtain ⟨setId, k, ⟨x, ys⟩, fmt, token⟩ := r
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


/-! ## The same, with the result as a byte array

`combinePacked` still returns the rebuilt bytes as a list. `combineBytes` writes them into a byte
array and compares byte arrays, so nothing as long as the secret is ever a list. -/

/-- A list of field elements as a byte array. -/
def packBytes (l : List GF256) : ByteArray := (l.map (·.val)).toByteArray

/-- Loop for `interpolateBytes`: bytes `b, b + 1, …` (`n` of them) are appended to `acc`. -/
def interpolateInto (ws : List GF256) (ps : List PackedRecord) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, b, acc =>
    interpolateInto ws ps n (b + 1) (acc.push (dot ws (ps.map fun p => ⟨p.payload.get! b⟩)).val)

/-- `interpolatePacked`, written into a byte array (`interpolateBytes_eq`). -/
def interpolateBytes (ws : List GF256) (ps : List PackedRecord) : ByteArray :=
  let len := (ps.head?.map (·.payload.size)).getD 0
  interpolateInto ws ps len 0 (ByteArray.emptyWithCapacity len)

/-- Loop for `sameByteArrays`: the XOR of each pair of bytes is OR-ed into `acc`. -/
def diffInto (a b : ByteArray) : Nat → Nat → UInt8 → UInt8
  | 0, _, acc => acc
  | n + 1, i, acc => diffInto a b n (i + 1) (acc ||| (a.get! i ^^^ b.get! i))

/-- `sameBytes` on byte arrays: equality without stopping at the first difference
(`sameByteArrays_eq`). -/
def sameByteArrays (a b : ByteArray) : Bool :=
  a.size == b.size && diffInto a b a.size 0 0 == 0

/-- `combine` on packed records, with the rebuilt bytes as a byte array (`combineBytes_eq`). -/
def combineBytes (k : Nat) (ps : List PackedRecord) : Except CombineError ByteArray :=
  if ps.length < k then .error .tooFewShares
  else if ps.any (·.x == 0) then .error .zeroIndex
  else if !(ps.map (·.x)).Nodup then .error .duplicateIndex
  else if !ps.all (·.payload.size == (ps.head?.map (·.payload.size)).getD 0) then
    .error .lengthMismatch
  else if !(ps.drop k).all (fun p => sameByteArrays
      (interpolateBytes (lagrangeWeightsAt p.x ((ps.take k).map (·.x))) (ps.take k))
      p.payload) then
    .error .inconsistent
  else .ok (interpolateBytes (lagrangeWeights (ps.map (·.x))) ps)

/-- The bytes of a byte array, as a list, as a byte array again. -/
theorem toByteArray_toList (a : ByteArray) : a.data.toList.toByteArray = a := by
  apply ByteArray.ext; simp

/-- Unpacking packed bytes gives the list back. -/
theorem toList_packBytes (l : List GF256) : (packBytes l).data.toList.map GF256.mk = l := by
  simp [packBytes, List.map_map, Function.comp_def]

/-- Reading the bytes of an array one by one gives the list of its bytes. -/
theorem map_get!_range (a : ByteArray) :
    (List.range' 0 a.size).map a.get! = a.data.toList := by
  obtain ⟨data⟩ := a
  apply List.ext_getElem
  · simp [ByteArray.size]
  · intro i h1 h2
    have hi : i < data.size := by simpa [ByteArray.size] using h1
    simp [ByteArray.get!, hi]

/-- `interpolateInto` appends the interpolated bytes. -/
theorem interpolateInto_eq (ws : List GF256) (ps : List PackedRecord) (n b : Nat)
    (acc : ByteArray) :
    interpolateInto ws ps n b acc = acc ++ ((List.range' b n).map fun b =>
      (dot ws (ps.map fun p => (⟨p.payload.get! b⟩ : GF256))).val).toByteArray := by
  induction n generalizing b acc with
  | zero => simp [interpolateInto]
  | succ n ih =>
    rw [interpolateInto, ih, List.range'_succ, List.map_cons, ← List.singleton_append,
      List.toByteArray_append, ← ByteArray.append_assoc, ByteArray.append_toByteArray_singleton]

/-- `interpolateBytes` is `interpolatePacked`, packed. -/
theorem interpolateBytes_eq (ws : List GF256) (ps : List PackedRecord) :
    interpolateBytes ws ps = packBytes (interpolatePacked ws ps) := by
  have he : ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty := fun _ => rfl
  simp [interpolateBytes, interpolatePacked, interpolateInto_eq, packBytes, List.map_map,
    Function.comp_def, List.range_eq_range', he]

/-- `diffInto` is the OR of the XORs of the bytes it reads. -/
theorem diffInto_eq (a b : ByteArray) (n i : Nat) (acc : UInt8) :
    diffInto a b n i acc
      = ((List.range' i n).map fun i => a.get! i ^^^ b.get! i).foldl (· ||| ·) acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih => simp [diffInto, ih, List.range'_succ]

/-- `sameByteArrays` is `sameBytes` on the lists of the bytes. -/
theorem sameByteArrays_eq (a b : ByteArray) :
    sameByteArrays a b = sameBytes (a.data.toList.map GF256.mk) (b.data.toList.map GF256.mk) := by
  simp only [sameByteArrays, sameBytes, diffInto_eq, List.length_map, Array.length_toList,
    ByteArray.size_data]
  by_cases h : a.size = b.size
  · have hz : (List.range' 0 a.size).map (fun i => a.get! i ^^^ b.get! i)
        = List.zipWith (fun u v => (u + v).val) (a.data.toList.map GF256.mk)
            (b.data.toList.map GF256.mk) := by
      rw [List.zipWith_map, ← map_get!_range a, ← map_get!_range b, ← h, List.zipWith_map,
        List.zipWith_self]
      rfl
    rw [hz]
  · have hf : (a.size == b.size) = false := by simpa using h
    simp only [hf, Bool.false_and]

/-- `combineBytes` is `combinePacked`, with the result packed. -/
theorem combineBytes_eq (k : Nat) (ps : List PackedRecord) :
    combineBytes k ps = (combinePacked k ps).map packBytes := by
  unfold combineBytes combinePacked
  simp only [interpolateBytes_eq, sameByteArrays_eq, toList_packBytes, PackedRecord.ys]
  repeat' split
  all_goals first | rfl | simp only [*, ↓reduceIte, Except.map, Bool.false_eq_true]

/-! ## Loops over a range of bytes -/

/-- Do the `n` bytes from position `i` all satisfy `p`? -/
def allBytes (p : UInt8 → Bool) (bs : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => if p (bs.get! i) then allBytes p bs n (i + 1) else false

/-- `allBytes` is `List.all` on the bytes it reads. -/
theorem allBytes_eq (p : UInt8 → Bool) (bs : ByteArray) (n i : Nat) :
    allBytes p bs n i = ((List.range' i n).map bs.get!).all p := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [allBytes, ih, List.range'_succ, List.map_cons, List.all_cons]
    cases p (bs.get! i) <;> simp

/-- `allBytes` over the whole array is `List.all` on its bytes. -/
theorem allBytes_all (p : UInt8 → Bool) (a : ByteArray) :
    allBytes p a a.size 0 = a.data.toList.all p := by
  rw [allBytes_eq, map_get!_range]

end QedShare.Cli
