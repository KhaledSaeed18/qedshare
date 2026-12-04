import QedShareCli.Packed

/-!
# Reading a hex share straight into a packed record

`decodeShare` (in `Pipeline`) is written for the proofs: it turns the text of a share into lists
of characters and bytes, 24 bytes of memory per element, several times over. For a share of a
1 MiB secret (2 MiB of hex) that is well over 100 MB while one share is read.

`decodePacked` reads a hex share from its UTF-8 bytes without any such list. It does not repeat
the steps of `decodeShare` one by one. It reads a candidate record from the bytes at the
positions the format gives (`parsePacked`, about which nothing needs to be proven), writes that
record back as bytes (`encodePacked`), and accepts the candidate only if the input is exactly
those bytes, followed by whitespace. Then the input is the share text `split` would write for
that record, and `decodeShare_encodeRecord` says `decodeShare` reads it as that record.

Anything else (word shares, upper-case hex, leading whitespace, a damaged share, text that is no
share) goes to `decodeShare` itself. `decodePacked_eq` proves that both branches return exactly
what `decodeShare` returns, packed.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- The byte of the lowercase hex digit for the low 4 bits of `n`. -/
def hexByte (n : UInt8) : UInt8 := (Hex.digit n).toUInt8

/-- Append the hex digits of the `n` bytes of `src` from position `i` to `acc`. -/
def hexInto (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, i, acc =>
    hexInto src n (i + 1) ((acc.push (hexByte (src.get! i >>> 4))).push (hexByte (src.get! i)))

/-- Feed the `n` bytes of `src` from position `i` into the running CRC-32 state. -/
def crcInto (src : ByteArray) : Nat → Nat → UInt32 → UInt32
  | 0, _, st => st
  | n + 1, i, st => crcInto src n (i + 1) (Crc32.updateByte st (src.get! i))

/-- The checksum of a packed record, read from the byte array (`checksumPacked_eq`). -/
def checksumPacked (p : PackedRecord) : UInt32 :=
  let pre : List UInt8 := (match p.fmt with | .v1 => [] | .v2 => [2] | .v3 => [3]) ++
    (Crc32.toBytes p.setId ++ [p.k, p.x.val])
  let st := crcInto p.payload p.payload.size 0 (pre.foldl Crc32.updateByte 0xFFFFFFFF)
  ((p.token.map (·.val)).foldl Crc32.updateByte st) ^^^ 0xFFFFFFFF

/-- The UTF-8 bytes of the hex share text of a packed record (`encodePacked_eq`). -/
def encodePacked (p : PackedRecord) : ByteArray :=
  let head : List Char := tag p.fmt ++ '-' :: Hex.encode (Crc32.toBytes p.setId) ++
    '-' :: Hex.encode [p.k] ++ '-' :: Hex.encode [p.x.val] ++ ['-']
  let tail : List Char := tokenField p.record ++
    '-' :: Hex.encode (Crc32.toBytes (checksumPacked p))
  hexInto p.payload p.payload.size 0 (head.map Char.toUInt8).toByteArray ++
    (tail.map Char.toUInt8).toByteArray

/-- The byte written as the two hex digits at positions `i` and `i + 1`, if they are hex digits. -/
def hexAt (bs : ByteArray) (i : Nat) : Option UInt8 := do
  let h ← Hex.undigit (Char.ofNat (bs.get! i).toNat)
  let l ← Hex.undigit (Char.ofNat (bs.get! (i + 1)).toNat)
  pure (h <<< 4 ||| l)

/-- Read hex digit pairs from position `i` (at most `n` of them) into `acc`, up to the first
byte that is not a hex digit. Returns the bytes read and the position after them. -/
def unhexInto (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray × Nat
  | 0, i, acc => (acc, i)
  | n + 1, i, acc =>
    match hexAt bs i with
    | some b => unhexInto bs n (i + 2) (acc.push b)
    | none => (acc, i)

/-- A candidate record, read from the positions a hex share has its fields at:
`qsN-<8>-<2>-<2>-<payload>[-<32>]-<8>`. This only has to be right for well-formed shares:
`decodePacked` checks the candidate against the input before using it. -/
def parsePacked (bs : ByteArray) : Option PackedRecord := do
  let fmt ← match bs.get! 2 with
    | 49 => some Fmt.v1
    | 50 => some Fmt.v2
    | 51 => some Fmt.v3
    | _ => none
  let setId ← fromBytes4 (← [4, 6, 8, 10].mapM (hexAt bs))
  let k ← hexAt bs 13
  let x ← hexAt bs 16
  let (payload, i) := unhexInto bs (bs.size / 2) 19 (ByteArray.emptyWithCapacity (bs.size / 2))
  let token ← match fmt with
    | .v3 => (List.range 16).mapM fun t => hexAt bs (i + 1 + 2 * t)
    | _ => some []
  pure ⟨setId, k, ⟨x⟩, fmt, token.map GF256.mk, payload⟩

/-- Space, tab, carriage return or line feed: the bytes of the characters `trimWs` removes. -/
def isWsByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 10

/-- Read one share, hex or words, into a packed record. A hex share as `split` writes it
(possibly followed by whitespace) is read from its bytes; everything else by `decodeShare`.
Returns exactly what `decodeShare` returns, packed (`decodePacked_eq`). -/
def decodePacked (label : String) (s : String) : Except String PackedRecord :=
  let bs := s.toUTF8
  match parsePacked bs with
  | some p =>
    let enc := encodePacked p
    let rest := bs.extract enc.size bs.size
    if p.token.length = tokenLen p.fmt ∧ p.payload.size ≤ maxSecretBytes + tagBytes .v3 255 ∧
        bs = enc ++ rest ∧ rest.data.toList.all isWsByte = true then
      .ok p
    else (decodeShare label s).map packRecord
  | none => (decodeShare label s).map packRecord

/-! ## `decodePacked = decodeShare`, packed -/

/-- Reading the bytes of an array one by one gives the list of its bytes. -/
theorem map_get!_range (a : ByteArray) :
    (List.range' 0 a.size).map a.get! = a.data.toList := by
  obtain ⟨data⟩ := a
  apply List.ext_getElem
  · simp [ByteArray.size]
  · intro i h1 h2
    have hi : i < data.size := by simpa [ByteArray.size] using h1
    simp [ByteArray.get!, hi]

/-- `crcInto` is the CRC fold over the bytes it reads. -/
theorem crcInto_eq (src : ByteArray) (n i : Nat) (st : UInt32) :
    crcInto src n i st = ((List.range' i n).map src.get!).foldl Crc32.updateByte st := by
  induction n generalizing i st with
  | zero => rfl
  | succ n ih => simp [crcInto, ih, List.range'_succ]

/-- The checksum read from the byte array is the checksum of the record. -/
theorem checksumPacked_eq (p : PackedRecord) : checksumPacked p = checksum p.record := by
  simp only [checksumPacked, checksum, checkedBytes, Crc32.crc32, crcInto_eq, map_get!_range,
    PackedRecord.record, PackedRecord.share, PackedRecord.ys, List.foldl_append, List.map_map,
    Function.comp_def, List.map_id']
  rfl

/-- `hexInto` appends the hex digits of the bytes it reads. -/
theorem hexInto_eq (src : ByteArray) (n i : Nat) (acc : ByteArray) :
    hexInto src n i acc = acc ++ (((List.range' i n).map src.get!).flatMap fun (b : UInt8) =>
      [hexByte (b >>> 4), hexByte b]).toByteArray := by
  induction n generalizing i acc with
  | zero => simp [hexInto]
  | succ n ih =>
    rw [hexInto, ih, List.range'_succ, List.map_cons, List.flatMap_cons,
      List.toByteArray_append, ← ByteArray.append_assoc]
    congr 1
    rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
      ByteArray.append_assoc, ← List.toByteArray_append]
    rfl

/-- The bytes of hex-encoded text are the hex digit bytes of each byte. -/
theorem map_toUInt8_hexEncode (bs : List UInt8) :
    (Hex.encode bs).map Char.toUInt8 = bs.flatMap fun (b : UInt8) => [hexByte (b >>> 4), hexByte b] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Hex.encode, Hex.encodeByte, ih, hexByte]

/-- An ASCII character is one byte in UTF-8. -/
theorem utf8EncodeChar_ascii (c : Char) (h : c.val.toNat ≤ 0x7f) :
    String.utf8EncodeChar c = [c.toUInt8] := by
  simp only [String.utf8EncodeChar, Char.toUInt8, UInt32.toUInt8, Nat.toUInt8, h, ↓reduceIte]

/-- The UTF-8 bytes of ASCII text are its characters as bytes. -/
theorem utf8Encode_ascii (l : List Char) (h : ∀ c ∈ l, c.val.toNat ≤ 0x7f) :
    l.utf8Encode = (l.map Char.toUInt8).toByteArray := by
  unfold List.utf8Encode
  congr 1
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, utf8EncodeChar_ascii c (h c (by simp)),
      ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    rfl

/-- A hex digit is ASCII. -/
theorem digit_ascii (n : UInt8) : (Hex.digit n).val.toNat ≤ 0x7f := by
  unfold Hex.digit
  split <;> decide

/-- Hex-encoded text is ASCII. -/
theorem hexEncode_ascii (bs : List UInt8) : ∀ c ∈ Hex.encode bs, c.val.toNat ≤ 0x7f := by
  induction bs with
  | nil => simp [Hex.encode]
  | cons b bs ih =>
    intro c hc
    simp only [Hex.encode, Hex.encodeByte, List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact digit_ascii _
    · exact digit_ascii _
    · exact ih c hc

/-- A hex share is ASCII. -/
theorem hex_ascii (r : ShareRecord) : ∀ c ∈ encodeChars r, c.val.toNat ≤ 0x7f := by
  intro c hc
  have htag : ∀ c ∈ tag r.fmt, c.val.toNat ≤ 0x7f := by
    cases r.fmt <;> decide
  have htok : ∀ c ∈ tokenField r, c.val.toNat ≤ 0x7f := by
    unfold tokenField
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hexEncode_ascii _ c hc
    · simp
  simp only [encodeChars, List.mem_append, List.mem_cons] at hc
  rcases hc with ((((((h | rfl | h) | rfl | h) | rfl | h) | rfl | h) | h) | rfl | h)
  all_goals first
    | exact htag c h
    | exact htok c h
    | exact hexEncode_ascii _ c h
    | decide

/-- `encodePacked` is the UTF-8 encoding of the record's hex share text. -/
theorem encodePacked_eq (p : PackedRecord) :
    encodePacked p = (encodeChars p.record).utf8Encode := by
  rw [utf8Encode_ascii _ (hex_ascii _)]
  simp only [encodePacked, hexInto_eq, map_get!_range, checksumPacked_eq, ← List.toByteArray_append,
    ← map_toUInt8_hexEncode, ← List.map_append]
  congr 2
  simp [encodeChars, PackedRecord.record, PackedRecord.share, PackedRecord.ys, List.map_map,
    Function.comp_def]

/-- The whitespace character with byte `b` (a space for any other byte). -/
def wsChar (b : UInt8) : Char :=
  if b = 9 then '\t' else if b = 13 then '\r' else if b = 10 then '\n' else ' '

/-- A whitespace byte is the UTF-8 encoding of a whitespace character. -/
theorem wsChar_spec (b : UInt8) (h : isWsByte b = true) :
    String.utf8EncodeChar (wsChar b) = [b] ∧ (wsChar b).isWhitespace = true := by
  revert b; decide

/-- Whitespace bytes are the UTF-8 encoding of whitespace characters. -/
theorem utf8Encode_wsChar (bs : List UInt8) (h : bs.all isWsByte = true) :
    (bs.map wsChar).utf8Encode = bs.toByteArray := by
  unfold List.utf8Encode
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.flatMap_cons, (wsChar_spec b h.1).1, ih h.2]
    rfl

/-- `trimWs` removes whitespace after non-empty text that contains none. -/
theorem trimWs_append_ws (l post : List Char) (hne : l ≠ [])
    (h : ∀ c ∈ l, c.isWhitespace = false) (hp : ∀ c ∈ post, c.isWhitespace = true) :
    trimWs (String.ofList (l ++ post)) = String.ofList l := by
  have h1 : (l ++ post).dropWhile Char.isWhitespace = l ++ post := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a l => simp [h a (by simp)]
  have h2 : (l.reverse).dropWhile Char.isWhitespace = l.reverse :=
    dropWhile_of_head _ _ fun c hc => h c (by simpa using List.mem_of_mem_head? hc)
  rw [trimWs, String.toList_ofList, h1, List.reverse_append,
    List.dropWhile_append_of_pos (by simpa using hp), h2, List.reverse_reverse]

/-- **`decodePacked` reads what `decodeShare` reads, packed.** For every label and text,
`decodePacked` returns the packed record of the record `decodeShare` returns, or the same
error. -/
theorem decodePacked_eq (label s : String) :
    decodePacked label s = (decodeShare label s).map packRecord := by
  unfold decodePacked
  simp only []
  split
  case h_2 => rfl
  rename_i p _
  split
  case isFalse => rfl
  rename_i h
  obtain ⟨htok, hmax, hbs, hws⟩ := h
  -- The input is the share text of `p.record`, followed by whitespace.
  have hs : s = String.ofList (encodeChars p.record ++
      ((s.toUTF8.extract (encodePacked p).size s.toUTF8.size).data.toList.map wsChar)) := by
    apply String.toByteArray_inj.mp
    rw [String.toByteArray_ofList, List.utf8Encode_append, utf8Encode_wsChar _ hws,
      ← encodePacked_eq]
    have hrest : ∀ a : ByteArray, a.data.toList.toByteArray = a := by
      intro a; apply ByteArray.ext; simp
    rw [hrest]
    exact hbs
  have hns := hex_not_ws p.record
  have htrim : trimWs s = Encoding.encode p.record := by
    rw [hs, Encoding.encode]
    exact trimWs_append_ws _ _ (by simp [encodeChars]) hns (by
      intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact (wsChar_spec b (List.all_eq_true.mp hws b hb)).2)
  have hdec : decodeShare label s = decodeShare label (Encoding.encode p.record) := by
    simp only [decodeShare, htrim, Encoding.encode, trimWs_of_not_ws _ hns]
  have hok := decodeShare_encodeRecord label .hex p.record htok
    (by simpa [PackedRecord.record, PackedRecord.share, PackedRecord.ys] using hmax) (by simp)
  rw [hdec, show Encoding.encode p.record = encodeRecord .hex p.record from rfl, hok]
  simp [Except.map, packRecord_record]

end QedShare.Cli
