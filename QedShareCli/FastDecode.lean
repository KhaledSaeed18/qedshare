import QedShareCli.Packed

/-!
# Reading a hex share straight into a packed record

`decodeShare` (in `Pipeline`) is written for the proofs: it turns the text of a share into lists
of characters and bytes, 24 bytes of memory per element, several times over. For a share of a
1 MiB secret (2 MiB of hex) that is well over 100 MB while one share is read.

`decodePacked` reads a hex share from its UTF-8 bytes without any such list. It does not repeat
the steps of `decodeShare` one by one. It reads a candidate record and a checksum from the bytes
at the positions the format gives (`parsePacked`, about which nothing needs to be proven), writes
them back as bytes (`encodePacked`), and uses the candidate only if the input is exactly those
bytes, with whitespace before and after. Then the input is the share text of that record with
that checksum, and `decodeShare_encodeCharsCrc` says what `decodeShare` does with it: it returns
the record if the checksum is the record's, and the checksum error otherwise.

Anything else (word shares, upper-case hex, text that is not laid out as a share) goes to
another reader, given as an argument: `decodeAscii` for ASCII text and `decodeShare` itself for
the rest (`AsciiDecode`). `decodeFormWith_eq` proves that both branches return exactly what
`decodeShare` returns, packed.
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

/-- Append the bytes of a list to `acc`, one by one (so that `acc` keeps its capacity). -/
def pushAll (acc : ByteArray) (l : List UInt8) : ByteArray := l.foldl ByteArray.push acc

/-- `pushAll` appends the list. -/
theorem pushAll_eq (acc : ByteArray) (l : List UInt8) : pushAll acc l = acc ++ l.toByteArray := by
  unfold pushAll
  induction l generalizing acc with
  | nil => apply ByteArray.ext; simp
  | cons b l ih => rw [List.foldl_cons, ih]; apply ByteArray.ext; simp

/-- An empty array with room for `n` bytes is an empty array. -/
theorem emptyWithCapacity_append (n : Nat) (a : ByteArray) :
    ByteArray.emptyWithCapacity n ++ a = a := by
  apply ByteArray.ext
  simp [ByteArray.emptyWithCapacity]
  rfl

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

/-- The hex share text of a record, with `crc` in the checksum field. With the record's own
checksum this is `encodeChars` (`encodeCharsCrc_checksum`); with another one it is a share whose
checksum does not match. -/
def encodeCharsCrc (r : ShareRecord) (crc : UInt32) : List Char :=
  tag r.fmt ++ '-' :: Hex.encode (Crc32.toBytes r.setId) ++ '-' :: Hex.encode [r.k] ++
    '-' :: Hex.encode [r.share.x.val] ++ '-' :: Hex.encode (r.share.ys.map (·.val)) ++
    tokenField r ++ '-' :: Hex.encode (Crc32.toBytes crc)

/-- The UTF-8 bytes of the hex share text of a packed record with `crc` in the checksum field
(`encodePacked_eq`). -/
def encodePacked (p : PackedRecord) (crc : UInt32) : ByteArray :=
  let head : List Char := tag p.fmt ++ '-' :: Hex.encode (Crc32.toBytes p.setId) ++
    '-' :: Hex.encode [p.k] ++ '-' :: Hex.encode [p.x.val] ++ ['-']
  -- The token field, as `tokenField` writes it (without building the record, whose payload
  -- would be a list).
  let tok : List Char := match p.fmt with
    | .v3 => '-' :: Hex.encode (p.token.map (·.val))
    | _ => []
  let tail : List Char := tok ++ '-' :: Hex.encode (Crc32.toBytes crc)
  -- The array is made once, with room for the whole text.
  let room := ByteArray.emptyWithCapacity (head.length + 2 * p.payload.size + tail.length)
  pushAll (hexInto p.payload p.payload.size 0 (pushAll room (head.map Char.toUInt8)))
    (tail.map Char.toUInt8)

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

/-- A candidate record and checksum, read from the positions a hex share starting at byte `o`
has its fields at: `qsN-<8>-<2>-<2>-<payload>[-<32>]-<8>`. This only has to be right for
well-formed shares: `decodePacked` checks the candidate against the input before using it. -/
def parsePacked (bs : ByteArray) (o : Nat) : Option (PackedRecord × UInt32) := do
  let fmt ← match bs.get! (o + 2) with
    | 49 => some Fmt.v1
    | 50 => some Fmt.v2
    | 51 => some Fmt.v3
    | _ => none
  let setId ← fromBytes4 (← [4, 6, 8, 10].mapM fun t => hexAt bs (o + t))
  let k ← hexAt bs (o + 13)
  let x ← hexAt bs (o + 16)
  let (payload, i) := unhexInto bs (bs.size / 2) (o + 19) (ByteArray.emptyWithCapacity (bs.size / 2))
  let token ← match fmt with
    | .v3 => (List.range 16).mapM fun t => hexAt bs (i + 1 + 2 * t)
    | _ => some []
  let j := match fmt with
    | .v3 => i + 34
    | _ => i + 1
  let crc ← fromBytes4 (← [0, 2, 4, 6].mapM fun t => hexAt bs (j + t))
  pure (⟨setId, k, ⟨x⟩, fmt, token.map GF256.mk, payload⟩, crc)

/-- Space, tab, carriage return or line feed: the bytes of the characters `trimWs` removes. -/
def isWsByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 10

/-- What a reader of shares into packed records has to return: whether the text is in the hex
form (`looksHex`), and the packed record `decodeShare` returns, or its error. -/
def readerSpec (label : String) (s : String) : Bool × Except String PackedRecord :=
  (looksHex (trimWs s), (decodeShare label s).map packRecord)

/-- Read one share from the UTF-8 bytes `bs` of its text into a packed record, and say whether
it is in the hex form. Text laid out as a hex share, with whitespace around it, is read here
(also when its checksum does not match); for everything else the answer is `other ()`. -/
def decodeFormB (other : Unit → Bool × Except String PackedRecord) (label : String)
    (bs : ByteArray) : Bool × Except String PackedRecord :=
  let o := skipWs bs bs.size 0
  match parsePacked bs o with
  | some (p, crc) =>
    let enc := encodePacked p crc
    let e := o + enc.size
    -- First a look at what follows the candidate, without copying it: a file with many shares
    -- starts like a share, and what follows is megabytes of other shares.
    if p.token.length = tokenLen p.fmt ∧ p.payload.size ≤ maxSecretBytes + tagBytes .v3 255 ∧
        allBytes isWsByte bs (bs.size - e) e = true then
      let pre := bs.extract 0 o
      let rest := bs.extract e bs.size
      if bs = pre ++ enc ++ rest ∧ allBytes isWsByte pre pre.size 0 = true ∧
          allBytes isWsByte rest rest.size 0 = true then
        (true, if checksumPacked p = crc then .ok p
          else .error s!"{label}: {describeDecodeError .badChecksum}")
      else other ()
    else other ()
  | none => other ()

/-- Read one share, hex or words, into a packed record, and say whether it is in the hex form.
A well-formed hex share is read from its bytes (`decodeFormB`); everything else by `other`.
Returns `readerSpec` if `other` does (`decodeFormWith_eq`). -/
def decodeFormWith (other : String → String → Bool × Except String PackedRecord)
    (label : String) (s : String) : Bool × Except String PackedRecord :=
  decodeFormB (fun _ => other label s) label s.toUTF8

/-! ## `decodePacked = decodeShare`, packed -/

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

/-- A hex share is ASCII, whatever its checksum field. -/
theorem hex_ascii (r : ShareRecord) (crc : UInt32) :
    ∀ c ∈ encodeCharsCrc r crc, c.val.toNat ≤ 0x7f := by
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
  simp only [encodeCharsCrc, List.mem_append, List.mem_cons] at hc
  rcases hc with ((((((h | rfl | h) | rfl | h) | rfl | h) | rfl | h) | h) | rfl | h)
  all_goals first
    | exact htag c h
    | exact htok c h
    | exact hexEncode_ascii _ c h
    | decide

/-- A hex share contains no whitespace, whatever its checksum field. -/
theorem hexCrc_not_ws (r : ShareRecord) (crc : UInt32) :
    ∀ c ∈ encodeCharsCrc r crc, c.isWhitespace = false := by
  intro c hc
  have htag : ∀ c ∈ tag r.fmt, c.isWhitespace = false := by
    cases r.fmt <;> decide
  have htok : ∀ c ∈ tokenField r, c.isWhitespace = false := by
    unfold tokenField
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hexEncode_not_ws _ c hc
    · simp
  simp only [encodeCharsCrc, List.mem_append, List.mem_cons] at hc
  rcases hc with ((((((h | rfl | h) | rfl | h) | rfl | h) | rfl | h) | h) | rfl | h)
  all_goals first
    | exact htag c h
    | exact htok c h
    | exact hexEncode_not_ws _ c h
    | decide

/-- A hex share has at most `61 + 2·(payload bytes)` characters, whatever its checksum field. -/
theorem length_hexCrc_le (r : ShareRecord) (crc : UInt32) (h : r.token.length = tokenLen r.fmt) :
    (encodeCharsCrc r crc).length ≤ 61 + 2 * r.share.ys.length := by
  obtain ⟨setId, k, ⟨x, ys⟩, f, tok⟩ := r
  cases f <;>
    simp_all [encodeCharsCrc, tag, tokenField, tokenLen, length_hexEncode, Crc32.toBytes]
  all_goals omega

/-- With the record's own checksum, `encodeCharsCrc` is `encodeChars`. -/
theorem encodeCharsCrc_checksum (r : ShareRecord) : encodeCharsCrc r (checksum r) = encodeChars r :=
  rfl

/-- Decoding share text with `crc` in the checksum field gives the record if `crc` is the
record's checksum, and the checksum error otherwise. -/
theorem decodeChars_encodeCharsCrc (r : ShareRecord) (crc : UInt32)
    (h : r.token.length = tokenLen r.fmt) :
    decodeChars (encodeCharsCrc r crc)
      = if checksum r = crc then .ok r else .error .badChecksum := by
  obtain ⟨setId, k, ⟨⟨x⟩, ys⟩, f, tok⟩ := r
  have hd := Hex.dash_not_mem_encode
  have htag := dash_not_mem_tag f
  cases f with
  | v3 =>
    simp only [encodeCharsCrc, tokenField, decodeChars, List.append_assoc, List.cons_append]
    rw [splitDash_append _ _ htag, splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_append _ _ (hd _), splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_of_not_mem _ (hd _)]
    simp only [tokenLen] at h
    simp [fmtOfTag_tag, decodeFields, Hex.decode_encode, fromBytes4_toBytes, List.map_map,
      Function.comp_def, h, tokenLen]
  | v1 | v2 =>
    simp only [tokenLen, List.length_eq_zero_iff] at h
    subst h
    simp only [encodeCharsCrc, tokenField, decodeChars, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [splitDash_append _ _ htag, splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_append _ _ (hd _), splitDash_append _ _ (hd _), splitDash_of_not_mem _ (hd _)]
    simp [fmtOfTag_tag, decodeFields, Hex.decode_encode, fromBytes4_toBytes, List.map_map,
      Function.comp_def, tokenLen, Hex.decode]

/-- **What the CLI's reader does with share text.** Share text of a record with `crc` in the
checksum field is read by `decodeShare` as that record if `crc` is the record's checksum, and
refused with the checksum error otherwise. (`decodeShare_encodeRecord` is the first case.) -/
theorem decodeShare_encodeCharsCrc (label : String) (r : ShareRecord) (crc : UInt32)
    (htok : r.token.length = tokenLen r.fmt)
    (hmax : r.share.ys.length ≤ maxSecretBytes + tagBytes .v3 255) :
    decodeShare label (String.ofList (encodeCharsCrc r crc))
      = if checksum r = crc then .ok r
        else .error s!"{label}: {describeDecodeError .badChecksum}" := by
  have hns := hexCrc_not_ws r crc
  have hdash : '-' ∈ encodeCharsCrc r crc := by simp [encodeCharsCrc]
  have hl := length_hexCrc_le r crc htok
  simp only [decodeShare, trimWs_of_not_ws _ hns, looksHex, String.toList_ofList,
    String.length_ofList]
  have hany : (encodeCharsCrc r crc).any Char.isWhitespace = false := by
    rw [List.any_eq_false]; intro c hc; simp [hns c hc]
  rw [List.contains_iff_mem.mpr hdash, hany]
  simp only [Bool.not_false, Bool.and_self, ite_true]
  have hc : ¬ ((encodeCharsCrc r crc).length > maxShareChars) := by
    simp only [maxShareChars]; omega
  simp only [hc, ↓reduceIte]
  rw [show Encoding.decode (String.ofList (encodeCharsCrc r crc))
      = (if checksum r = crc then .ok r else .error .badChecksum) by
    simp only [Encoding.decode, String.toList_ofList, decodeChars_encodeCharsCrc r crc htok]]
  by_cases hcrc : checksum r = crc
  · simp only [hcrc, ↓reduceIte]; rfl
  · simp only [hcrc, ↓reduceIte]; rfl

/-- `encodePacked` is the UTF-8 encoding of the record's hex share text with that checksum. -/
theorem encodePacked_eq (p : PackedRecord) (crc : UInt32) :
    encodePacked p crc = (encodeCharsCrc p.record crc).utf8Encode := by
  rw [utf8Encode_ascii _ (hex_ascii _ _)]
  simp only [encodePacked, pushAll_eq, emptyWithCapacity_append, hexInto_eq, map_get!_range,
    ← List.toByteArray_append,
    ← map_toUInt8_hexEncode, ← List.map_append]
  congr 2
  simp [encodeCharsCrc, PackedRecord.record, PackedRecord.share, PackedRecord.ys, List.map_map,
    Function.comp_def]
  unfold tokenField
  cases p.fmt <;> rfl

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

/-- `trimWs` removes whitespace around non-empty text that contains none. -/
theorem trimWs_ws_append_ws (pre l post : List Char) (hne : l ≠ [])
    (h : ∀ c ∈ l, c.isWhitespace = false) (hpre : ∀ c ∈ pre, c.isWhitespace = true)
    (hp : ∀ c ∈ post, c.isWhitespace = true) :
    trimWs (String.ofList (pre ++ l ++ post)) = String.ofList l := by
  have h1 : (pre ++ l ++ post).dropWhile Char.isWhitespace = l ++ post := by
    rw [List.append_assoc, List.dropWhile_append_of_pos (by simpa using hpre)]
    cases l with
    | nil => exact absurd rfl hne
    | cons a l => simp [h a (by simp)]
  have h2 : (l.reverse).dropWhile Char.isWhitespace = l.reverse :=
    dropWhile_of_head _ _ fun c hc => h c (by simpa using List.mem_of_mem_head? hc)
  rw [trimWs, String.toList_ofList, h1, List.reverse_append,
    List.dropWhile_append_of_pos (by simpa using hp), h2, List.reverse_reverse]

/-- Share text, whatever its checksum field, is in the hex form. -/
theorem looksHex_encodeCharsCrc (r : ShareRecord) (crc : UInt32) :
    looksHex (String.ofList (encodeCharsCrc r crc)) = true := by
  have hdash : '-' ∈ encodeCharsCrc r crc := by simp [encodeCharsCrc]
  have hany : (encodeCharsCrc r crc).any Char.isWhitespace = false := by
    rw [List.any_eq_false]; intro c hc; simp [hexCrc_not_ws r crc c hc]
  simp [looksHex, hany, hdash]

/-- **`decodeFormWith` reads what `decodeShare` reads, packed**, if the reader it is given for
the other texts does. For every label and text, it returns whether the text is in the hex form
(`looksHex`), and the packed record of the record `decodeShare` returns, or the same error. -/
theorem decodeFormWith_eq (other : String → String → Bool × Except String PackedRecord)
    (hother : ∀ label s, other label s = readerSpec label s) (label s : String) :
    decodeFormWith other label s = readerSpec label s := by
  unfold decodeFormWith decodeFormB
  simp only []
  split
  case h_2 => exact hother label s
  rename_i p crc _
  split
  case isFalse => exact hother label s
  rename_i h1
  split
  case isFalse => exact hother label s
  unfold readerSpec
  rename_i h2
  obtain ⟨htok, hmax, _⟩ := h1
  obtain ⟨hbs, hpre, hws⟩ := h2
  rw [allBytes_all] at hpre hws
  generalize hpreDef : (s.toUTF8.extract 0 (skipWs s.toUTF8 s.toUTF8.size 0)) = pre at hbs hpre
  generalize hrestDef : (s.toUTF8.extract (skipWs s.toUTF8 s.toUTF8.size 0 +
    (encodePacked p crc).size) s.toUTF8.size) = rest at hbs hws
  -- The input is the share text of `p.record` with checksum `crc`, with whitespace around it.
  have hs : s = String.ofList (pre.data.toList.map wsChar ++ encodeCharsCrc p.record crc ++
      rest.data.toList.map wsChar) := by
    apply String.toByteArray_inj.mp
    rw [String.toByteArray_ofList, List.utf8Encode_append, List.utf8Encode_append,
      utf8Encode_wsChar _ hws, utf8Encode_wsChar _ hpre, ← encodePacked_eq, toByteArray_toList,
      toByteArray_toList]
    exact hbs
  have hns := hexCrc_not_ws p.record crc
  have hwsOf : ∀ a : ByteArray, a.data.toList.all isWsByte = true →
      ∀ c ∈ a.data.toList.map wsChar, c.isWhitespace = true := by
    intro a ha c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact (wsChar_spec b (List.all_eq_true.mp ha b hb)).2
  have htrim : trimWs s = String.ofList (encodeCharsCrc p.record crc) := by
    rw [hs]
    exact trimWs_ws_append_ws _ _ _ (by simp [encodeCharsCrc]) hns (hwsOf _ hpre) (hwsOf _ hws)
  have hdec : decodeShare label s
      = decodeShare label (String.ofList (encodeCharsCrc p.record crc)) := by
    simp only [decodeShare, htrim, trimWs_of_not_ws _ hns]
  rw [hdec, htrim, looksHex_encodeCharsCrc, decodeShare_encodeCharsCrc label p.record crc htok
    (by simpa [PackedRecord.record, PackedRecord.share, PackedRecord.ys] using hmax),
    checksumPacked_eq]
  split <;> simp [Except.map, packRecord_record]

end QedShare.Cli
