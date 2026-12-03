import QedShareCli.Pipeline

/-!
# A memory-light `makeShares` for the executable

`makeShares` (in `Pipeline`) is written for the proofs: the random bytes are a `List UInt8`, they
are cut into one coefficient list per secret byte, and all shares are built before any is
encoded. A list costs 24 bytes of memory per element, so a 1 MiB secret with threshold 20 needed
over 1 GB, and far more for larger thresholds or many shares.

`makeSharesBytes` computes the same share strings from the random bytes as a `ByteArray`
(1 byte per byte). It reads each coefficient straight from the array while evaluating
(`hornerAt`), and builds and encodes one share at a time.

`makeSharesBytes_eq` proves that it returns exactly what `makeShares` returns on the same bytes,
for every input. So everything proven about `makeShares` holds for what the executable runs.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding Poly

/-- Where the coefficient bytes start in the random bytes: after the AMD key (`qs2`, `qs3`) and
the token polynomial (`qs3`). -/
def coeffOffset (fmt : Fmt) (k : Nat) : Nat :=
  match fmt with
  | .v1 => 0
  | .v2 => 16
  | .v3 => 16 + 16 * k

/-- Horner evaluation at `x` of the polynomial whose `c` coefficients are the random bytes at
positions `lo + t, lo + t + 1, …`, read straight from the array. -/
def hornerAt (random : ByteArray) (lo : Nat) (x : GF256) : Nat → Nat → GF256
  | 0, _ => 0
  | c + 1, t => ⟨random.get! (lo + t)⟩ + x * hornerAt random lo x c (t + 1)

/-- `makeShares` on random bytes given as a `ByteArray`, without turning them into lists.

When every input check passes it builds the shares directly; otherwise (an error, in practice)
it falls back to `makeShares` itself. `makeSharesBytes_eq` proves both branches equal
`makeShares`. -/
def makeSharesBytes (k n : Nat) (secret : List UInt8) (random : ByteArray)
    (setIdBytes : List UInt8) (form : ShareForm := .hex) (fmt : Fmt := .v3) :
    Except String (List String) :=
  -- The AMD key and the token polynomial come from the first `16 + 16k` bytes.
  let t := tagSecret fmt k secret (random.extract 0 (16 + 16 * k)).data.toList
  let off := coeffOffset fmt k
  if (Params.mk? k n).isSome ∧ secret ≠ [] ∧ secret.length ≤ maxSecretBytes ∧
      (form = .words → secret.length ≤ maxWordsSecretBytes k fmt) ∧
      randomBytesNeeded k secret.length fmt ≤ random.size ∧
      off + t.1.length * (k - 1) ≤ random.size then
    let bs := List.range t.1.length
    let setId := setIdOf setIdBytes
    .ok ((indices n).map fun x =>
      let ys := List.zipWith
        (fun s b => s + x * hornerAt random (off + b * (k - 1)) x (k - 1) 0) t.1 bs
      let token := match fmt with
        | .v3 => ByteCoords.toBytes (Token.tokenAt t.2.1 x)
        | _ => []
      encodeRecord form ⟨setId, k.toUInt8, ⟨x, ys⟩, fmt, token⟩)
  else makeShares k n secret random.data.toList setIdBytes form fmt

/-! ## `makeSharesBytes = makeShares` -/

/-- `hornerAt` is `Poly.eval` of the coefficients it reads. -/
theorem hornerAt_eq (random : ByteArray) (lo : Nat) (x : GF256) (c t : Nat) :
    hornerAt random lo x c t
      = eval ((List.range' t c).map fun i => (⟨random.get! (lo + i)⟩ : GF256)) x := by
  induction c generalizing t with
  | zero => rfl
  | succ c ih => simp [hornerAt, ih, List.range'_succ]

/-- The coefficients `tagSecret` leaves for the polynomials start at `coeffOffset`. -/
theorem tagSecret_rest (fmt : Fmt) (k : Nat) (secret random : List UInt8) :
    (tagSecret fmt k secret random).2.2 = random.drop (coeffOffset fmt k) := by
  cases fmt <;> simp [tagSecret, coeffOffset]

/-- The bytes to split and the token polynomial depend only on the first `16 + 16k` random
bytes. -/
theorem tagSecret_take (fmt : Fmt) (k : Nat) (secret random : List UInt8) :
    (tagSecret fmt k secret (random.take (16 + 16 * k))).1 = (tagSecret fmt k secret random).1 ∧
      (tagSecret fmt k secret (random.take (16 + 16 * k))).2.1
        = (tagSecret fmt k secret random).2.1 := by
  cases fmt <;> simp [tagSecret, List.take_take, List.drop_take]

/-- The first `m` bytes of a byte array, as a list. -/
theorem toList_extract_zero (random : ByteArray) (m : Nat) :
    (random.extract 0 m).data.toList = random.data.toList.take m := by
  simp [ByteArray.data_extract]

/-- Reading a byte of the array is reading it from the list of its bytes. -/
theorem get!_eq (random : ByteArray) (i : Nat) (h : i < random.size) :
    random.get! i = random.data.toList[i]'(by simpa using h) := by
  cases random with
  | mk data =>
    simp only [ByteArray.size] at h
    simp [ByteArray.get!, h]

/-- Chunk `b` of the randomness (`chunkRandomness`), when it lies inside the array, is the bytes
`hornerAt` reads. -/
theorem chunk_eq (random : ByteArray) (off b c : Nat) (h : off + b * c + c ≤ random.size) :
    ((random.data.toList.drop off).toArray.extract (b * c) ((b + 1) * c)).toList.map GF256.mk
      = (List.range' 0 c).map fun i => (⟨random.get! (off + b * c + i)⟩ : GF256) := by
  have hsz : random.data.toList.length = random.size := by simp
  have hmul : (b + 1) * c = b * c + c := Nat.succ_mul b c
  apply List.ext_getElem
  · simp only [List.length_map, Array.toList_extract, List.length_range', List.extract_eq_take_drop,
      List.length_take, List.length_drop, List.toList_toArray, hsz]
    omega
  · intro i h1 h2
    have hi : i < c := by simpa using h2
    simp only [List.getElem_map, Array.toList_extract, List.extract_eq_take_drop,
      List.toList_toArray, List.getElem_take, List.getElem_drop, List.getElem_range', Nat.zero_add,
      Nat.one_mul]
    rw [get!_eq random _ (by omega)]
    congr 2
    omega

/-- **The memory-light path computes exactly `makeShares`.** For every input, `makeSharesBytes`
on a byte array returns what `makeShares` returns on the list of its bytes. -/
theorem makeSharesBytes_eq (k n : Nat) (secret : List UInt8) (random : ByteArray)
    (sid : List UInt8) (form : ShareForm) (fmt : Fmt) :
    makeSharesBytes k n secret random sid form fmt
      = makeShares k n secret random.data.toList sid form fmt := by
  unfold makeSharesBytes
  simp only []
  split
  case isFalse => rfl
  rename_i h
  rw [toList_extract_zero, (tagSecret_take fmt k secret _).1] at h
  rw [toList_extract_zero, (tagSecret_take fmt k secret _).1, (tagSecret_take fmt k secret _).2]
  obtain ⟨hp, h1, h2, h3, h5, h6⟩ := h
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hp
  have hpk : p.k = k ∧ p.n = n := by
    unfold Params.mk? at hp'
    split at hp'
    · cases hp'; exact ⟨rfl, rfl⟩
    · cases hp'
  have hsz : random.data.toList.length = random.size := by simp
  have h3' : ¬ ((form == ShareForm.words) = true ∧ maxWordsSecretBytes k fmt < secret.length) := by
    rintro ⟨hb, hm⟩
    cases form
    · cases hb
    · exact absurd (h3 rfl) (by omega)
  unfold makeShares
  simp only [hp']
  simp [h1, Nat.not_lt.mpr h2, h3']
  simp only [Nat.not_lt.mpr h5, ↓reduceIte, tagSecret_rest]
  generalize (tagSecret fmt k secret random.data.toList).1 = tagged at h6 ⊢
  generalize (tagSecret fmt k secret random.data.toList).2.1 = G
  generalize hoff : coeffOffset fmt k = off at h6 ⊢
  -- Every chunk the specification cuts lies inside the array.
  have hin : ∀ b < tagged.length, off + b * (k - 1) + (k - 1) ≤ random.size := by
    intro b hb
    have hmul := Nat.mul_le_mul_right (k - 1) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at hmul
    omega
  have hvalid : ValidRand p tagged.length
      (chunkRandomness k tagged.length (random.data.toList.drop off)) := by
    refine ⟨by simp [chunkRandomness], ?_⟩
    intro r hr
    simp only [chunkRandomness, List.mem_map, List.mem_range] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    rw [chunk_eq random off b (k - 1) (hin b hb), hpk.1]
    simp
  have hys : ∀ x, List.zipWith (fun s r => eval (s :: r) x) tagged
        (chunkRandomness k tagged.length (random.data.toList.drop off))
      = List.zipWith (fun s b => s + x * hornerAt random (off + b * (k - 1)) x (k - 1) 0) tagged
          (List.range tagged.length) := by
    intro x
    apply List.ext_getElem
    · simp [chunkRandomness]
    · intro i h1 h2
      have hi : i < tagged.length := by simp at h2; omega
      simp only [List.getElem_zipWith, chunkRandomness, List.getElem_map, List.getElem_range,
        eval_cons]
      rw [chunk_eq random off i (k - 1) (hin i hi), hornerAt_eq]
  unfold split
  simp only [hvalid, ↓reduceIte, pure, Except.pure, List.map_map, hpk.2, Function.comp_def,
    shareAt, hys]
  rfl

end QedShare.Cli
