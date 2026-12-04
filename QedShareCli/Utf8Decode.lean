import QedShareCli.AsciiDecode

/-!
# Reading share text with characters that are not ASCII

No share has a character outside ASCII, but text given as a share can. `decodeAscii` only reads
ASCII bytes. `decodeUtf8` reads any other text without a list as long as the text:

* Hex text: every character that is not ASCII is replaced by `~` (on the bytes: `substBytes`),
  and the result is read by `decodeAscii`. `~` is not a hex digit, not `-`, not whitespace and
  not in a tag, so `decodeShare` returns the same for both texts (`decodeShare_subst`).
* Other text is only read if it is short once trimmed; longer text is too long to be a word
  share. The trimmed part is cut out of the bytes and checked (`trimmedReader`).

`decodeUtf8_eq` proves that it returns exactly what `decodeShare` returns.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-! ## Replacing characters that are not ASCII -/

/-- `c` if it is ASCII, `~` otherwise. -/
def substChar (c : Char) : Char := if c.val.toNat ≤ 0x7f then c else '~'

/-- `substChar` gives an ASCII character. -/
theorem substChar_ascii (c : Char) : (substChar c).val.toNat ≤ 0x7f := by
  unfold substChar
  split
  · assumption
  · decide

/-- `substChar` keeps ASCII characters. -/
theorem substChar_of_ascii (c : Char) (h : c.val.toNat ≤ 0x7f) : substChar c = c := by
  simp only [substChar, h, ↓reduceIte]

/-- A character that does not become `~` is kept. -/
theorem substChar_of_ne (c : Char) (h : substChar c ≠ '~') : substChar c = c := by
  unfold substChar at *
  split
  · rfl
  · rename_i hc; simp only [hc, ↓reduceIte] at h; exact absurd rfl h

/-- `substChar c` is an ASCII character other than `~` only if `c` is that character. -/
theorem substChar_eq_iff (c d : Char) (hd : d.val.toNat ≤ 0x7f) (hd' : d ≠ '~') :
    substChar c = d ↔ c = d := by
  constructor
  · intro h
    rw [← substChar_of_ne c (by rw [h]; exact hd')]; exact h
  · intro h
    rw [h, substChar_of_ascii d hd]

/-- `substChar` keeps whitespace, and makes none. -/
theorem substChar_ws (c : Char) : (substChar c).isWhitespace = c.isWhitespace := by
  have h : ∀ d : Char, d.val.toNat ≤ 0x7f → d ≠ '~' → ((substChar c = d) = (c = d)) :=
    fun d h1 h2 => propext (substChar_eq_iff c d h1 h2)
  simp only [Char.isWhitespace, h ' ' (by decide) (by decide), h '\t' (by decide) (by decide),
    h '\r' (by decide) (by decide), h '\n' (by decide) (by decide)]

/-- A character that is not ASCII is above every ASCII character. -/
theorem not_le_ascii (c d : Char) (h : ¬ c.val.toNat ≤ 0x7f) (hd : d.val.toNat ≤ 0x7f) :
    ¬ c ≤ d := by
  intro hc
  have := UInt32.le_iff_toNat_le.mp (Char.le_def.mp hc)
  omega

/-- `substChar` keeps hex digits, and makes none. -/
theorem undigit_substChar (c : Char) : Hex.undigit (substChar c) = Hex.undigit c := by
  unfold substChar
  split
  · rfl
  · rename_i h
    have h1 := not_le_ascii c '9' h (by decide)
    have h2 := not_le_ascii c 'f' h (by decide)
    have h3 := not_le_ascii c 'F' h (by decide)
    have hn : Hex.undigit '~' = none := by decide
    rw [hn]
    simp only [Hex.undigit, h1, h2, h3, and_false, ↓reduceIte]

/-- Hex-decoding does not see the replacement. -/
theorem hexDecode_map (l : List Char) : Hex.decode (l.map substChar) = Hex.decode l := by
  induction l using Hex.decode.induct with
  | case1 => rfl
  | case2 hi lo rest ih => simp only [List.map_cons, Hex.decode, undigit_substChar, ih]
  | case3 c => rfl

/-- Cutting at `-` does not see the replacement. -/
theorem splitDash_map (l : List Char) :
    splitDash (l.map substChar) = (splitDash l).map (List.map substChar) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : c = '-'
    · rw [h]; simp [splitDash, ih, substChar_of_ascii '-' (by decide)]
    · have h' : substChar c ≠ '-' :=
        fun e => h ((substChar_eq_iff c '-' (by decide) (by decide)).mp e)
      rw [List.map_cons, splitDash_cons_of_ne _ _ h', splitDash_cons_of_ne _ _ h, ih]
      cases splitDash l <;> rfl

/-- Text is replaced into ASCII text without `~` only if it is that text. -/
theorem map_substChar_eq_iff (t L : List Char) (hL : ∀ c ∈ L, c.val.toNat ≤ 0x7f ∧ c ≠ '~') :
    t.map substChar = L ↔ t = L := by
  induction t generalizing L with
  | nil => cases L <;> simp
  | cons a t ih =>
    cases L with
    | nil => simp
    | cons b L =>
      have hb := hL b (by simp)
      rw [List.map_cons, List.cons.injEq, List.cons.injEq, substChar_eq_iff a b hb.1 hb.2,
        ih L fun c hc => hL c (List.mem_cons_of_mem _ hc)]

/-- The tag does not see the replacement. -/
theorem fmtOfTag_map (t : List Char) : fmtOfTag (t.map substChar) = fmtOfTag t := by
  have h : ∀ f, ((t.map substChar = tag f) = (t = tag f)) := fun f =>
    propext (map_substChar_eq_iff t (tag f) (by cases f <;> decide))
  simp only [fmtOfTag, h]

/-- **Decoding does not see the replacement:** the text with every character that is not ASCII
replaced by `~` decodes to the same record, or fails with the same error. -/
theorem decodeChars_map (l : List Char) : decodeChars (l.map substChar) = decodeChars l := by
  unfold decodeChars
  rw [splitDash_map]
  generalize splitDash l = L
  rcases L with _ | ⟨t, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, fs⟩⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons.nil =>
    simp only [List.map_cons, List.map_nil, fmtOfTag_map, decodeFields, hexDecode_map]
  case cons.cons.cons.cons.cons.cons.cons.nil =>
    simp only [List.map_cons, List.map_nil, fmtOfTag_map, decodeFields, hexDecode_map]
  all_goals rfl

/-- Trimming does not see the replacement. -/
theorem trimWs_map (l : List Char) :
    trimWs (String.ofList (l.map substChar))
      = String.ofList ((trimWs (String.ofList l)).toList.map substChar) := by
  have hp : (Char.isWhitespace ∘ substChar) = Char.isWhitespace := funext substChar_ws
  simp only [trimWs, String.toList_ofList, List.dropWhile_map, hp, ← List.map_reverse]

/-- `looksHex` does not see the replacement. -/
theorem looksHex_map (l : List Char) :
    looksHex (String.ofList (l.map substChar)) = looksHex (String.ofList l) := by
  have hp : (Char.isWhitespace ∘ substChar) = Char.isWhitespace := funext substChar_ws
  have hc : (l.map substChar).contains '-' = l.contains '-' := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.contains_cons, List.contains_cons, ih]
      congr 1
      by_cases h : c = '-'
      · rw [h, substChar_of_ascii '-' (by decide)]
      · have h' : substChar c ≠ '-' :=
          fun e => h ((substChar_eq_iff c '-' (by decide) (by decide)).mp e)
        rw [beq_eq_false_iff_ne.mpr (Ne.symm h), beq_eq_false_iff_ne.mpr (Ne.symm h')]
  simp only [looksHex, String.toList_ofList, List.any_map, hp, hc]

/-- **`decodeShare` does not see the replacement in hex text.** -/
theorem decodeShare_subst (label : String) (l : List Char)
    (h : looksHex (trimWs (String.ofList l)) = true) :
    decodeShare label (String.ofList (l.map substChar)) = decodeShare label (String.ofList l) := by
  generalize hm : (trimWs (String.ofList l)).toList = m
  have hm' : trimWs (String.ofList l) = String.ofList m := by rw [← hm, String.ofList_toList]
  rw [hm'] at h
  have h2 : looksHex (String.ofList (m.map substChar)) = true := by rw [looksHex_map]; exact h
  simp only [decodeShare, trimWs_map, hm', h, h2, ↓reduceIte, String.length_ofList,
    List.length_map, Encoding.decode, String.toList_ofList, decodeChars_map]

/-- Text that is not hex and too long is not a word share. -/
theorem decodeShare_tooLong (label s : String) (h1 : looksHex (trimWs s) = false)
    (h2 : (trimWs s).length > maxWordShareChars) :
    decodeShare label s = .error s!"{label}: too long to be a word share" := by
  simp only [decodeShare, h1, h2, ↓reduceIte, Bool.false_eq_true]
  rfl

/-! ## The replacement on bytes -/

/-- What the replacement does to one byte of UTF-8: an ASCII byte is kept, the first byte of a
longer character becomes `~`, and its other bytes go away. -/
def substByte (b : UInt8) : Option UInt8 :=
  if b.toNat < 128 then some b else if b.toNat ≥ 192 then some 126 else none

/-- The first byte of a character of two, three or four bytes becomes `~`. -/
theorem substByte_lead (x : Nat) :
    substByte (UInt8.ofNat (x % 0x20 + 0xc0)) = some 126 ∧
      substByte (UInt8.ofNat (x % 0x10 + 0xe0)) = some 126 ∧
      substByte (UInt8.ofNat (x % 0x08 + 0xf0)) = some 126 := by
  simp only [substByte, UInt8.toNat_ofNat']
  refine ⟨?_, ?_, ?_⟩ <;> (split; · omega) <;> (split; · rfl) <;> omega

/-- The other bytes of such a character go away. -/
theorem substByte_cont (x : Nat) : substByte (UInt8.ofNat (x % 0x40 + 0x80)) = none := by
  simp only [substByte, UInt8.toNat_ofNat']
  split
  · omega
  · split
    · omega
    · rfl

/-- `substByte` on the bytes of a character gives the byte of the replaced character. -/
theorem filterMap_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).filterMap substByte = [(substChar c).toUInt8] := by
  by_cases h : c.val.toNat ≤ 0x7f
  · have hb : c.toUInt8.toNat < 128 := by
      simp only [Char.toUInt8, UInt32.toNat_toUInt8]; omega
    rw [utf8EncodeChar_ascii c h, substChar_of_ascii c h]
    simp only [List.filterMap_cons, List.filterMap_nil, substByte, hb, ↓reduceIte]
  · have hs : substChar c = '~' := by simp only [substChar, h, ↓reduceIte]
    rw [hs]
    simp only [String.utf8EncodeChar, h, ↓reduceIte]
    split
    · simp only [List.filterMap_cons, List.filterMap_nil, (substByte_lead _).1, substByte_cont]
      rfl
    · split
      · simp only [List.filterMap_cons, List.filterMap_nil, (substByte_lead _).2.1,
          substByte_cont]
        rfl
      · simp only [List.filterMap_cons, List.filterMap_nil, (substByte_lead _).2.2,
          substByte_cont]
        rfl

/-- `substByte` on the bytes of text gives the bytes of the replaced text. -/
theorem filterMap_utf8Encode (l : List Char) :
    l.utf8Encode.data.toList.filterMap substByte = (l.map substChar).map Char.toUInt8 := by
  unfold List.utf8Encode
  rw [toList_toByteArray]
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_utf8EncodeChar, ih]
    rfl

/-- Loop for `substBytes`. -/
def substLoop (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, i, acc =>
    substLoop bs n (i + 1) (match substByte (bs.get! i) with
      | some b => acc.push b
      | none => acc)

/-- The bytes of the text with every character that is not ASCII replaced by `~`
(`substBytes_toUTF8`). -/
def substBytes (bs : ByteArray) : ByteArray :=
  substLoop bs bs.size 0 (ByteArray.emptyWithCapacity bs.size)

/-- `substLoop` is `List.filterMap` on the bytes it reads. -/
theorem substLoop_eq (bs : ByteArray) (n i : Nat) (acc : ByteArray) :
    substLoop bs n i acc
      = acc ++ (((List.range' i n).map bs.get!).filterMap substByte).toByteArray := by
  induction n generalizing i acc with
  | zero => apply ByteArray.ext; simp [substLoop]
  | succ n ih =>
    simp only [substLoop, ih, List.range'_succ, List.map_cons, List.filterMap_cons]
    cases substByte (bs.get! i) with
    | none => rfl
    | some b => apply ByteArray.ext; simp

/-- `substBytes` is `List.filterMap` on the bytes. -/
theorem substBytes_data (bs : ByteArray) :
    (substBytes bs).data.toList = bs.data.toList.filterMap substByte := by
  rw [substBytes, substLoop_eq, map_get!_range]
  simp [ByteArray.emptyWithCapacity]
  rfl

/-- `substBytes` gives ASCII bytes. -/
theorem substBytes_ascii (bs : ByteArray) : ∀ b ∈ (substBytes bs).data.toList, b < 128 := by
  intro b hb
  rw [substBytes_data] at hb
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hb
  unfold substByte at ha
  split at ha
  · rename_i h
    rw [← Option.some.inj ha]
    exact UInt8.lt_iff_toNat_lt.mpr h
  · split at ha
    · rw [← Option.some.inj ha]; decide
    · exact absurd ha (by simp)

/-- `substBytes` on the bytes of a text gives the bytes of the replaced text. -/
theorem substBytes_toUTF8 (s : String) :
    substBytes s.toUTF8 = (String.ofList (s.toList.map substChar)).toUTF8 := by
  have h1 : s.toUTF8 = s.toList.utf8Encode := String.utf8Encode_toList.symm
  have h2 : (String.ofList (s.toList.map substChar)).toUTF8
      = ((s.toList.map substChar).map Char.toUInt8).toByteArray := by
    show (String.ofList _).toByteArray = _
    rw [String.toByteArray_ofList, utf8Encode_ascii]
    intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact substChar_ascii d
  rw [h2, ← toByteArray_toList (substBytes s.toUTF8), substBytes_data, h1, filterMap_utf8Encode]

/-! ## Trimming on the bytes -/

/-- Whitespace around text does not change what `trimWs` gives. -/
theorem trimWs_pad (pre m post : List Char) (hpre : ∀ c ∈ pre, c.isWhitespace = true)
    (hpost : ∀ c ∈ post, c.isWhitespace = true) :
    trimWs (String.ofList (pre ++ m ++ post)) = trimWs (String.ofList m) := by
  simp only [trimWs, String.toList_ofList]
  congr 2
  rw [List.append_assoc, List.dropWhile_append_of_pos hpre, List.dropWhile_append]
  split
  · rename_i he
    have hm : m.dropWhile Char.isWhitespace = [] := List.isEmpty_iff.mp he
    have hp : post.dropWhile Char.isWhitespace = [] := by
      rcases dropWhile_nil_or Char.isWhitespace post with ⟨hd, _⟩ | ⟨a, _, _, ha⟩
      · exact hd
      · rw [List.all_eq_true.mpr (by simpa using hpost)] at ha; exact absurd ha (by decide)
    rw [hm, hp]
  · rw [List.reverse_append, List.dropWhile_append_of_pos (by simpa using hpost)]

/-- A reader only looks at the trimmed text. -/
theorem readerSpec_congr (label s m : String) (h : trimWs s = trimWs m) :
    readerSpec label s = readerSpec label m := by
  simp only [readerSpec, decodeShare, h]

/-- Whitespace bytes are ASCII. -/
theorem isWsByte_ascii : ∀ b : UInt8, isWsByte b = true → b < 128 := by decide

/-- Whitespace bytes are the UTF-8 bytes of whitespace characters. -/
theorem ws_bytes (l : List UInt8) (h : l.all isWsByte = true) :
    (l.map asciiChar).utf8Encode = l.toByteArray ∧
      ∀ c ∈ l.map asciiChar, c.isWhitespace = true := by
  have hb : ∀ b ∈ l, isWsByte b = true := fun b hb => List.all_eq_true.mp h b hb
  constructor
  · rw [utf8Encode_ascii, List.map_map]
    · congr 1
      conv => rhs; rw [← List.map_id l]
      apply List.map_congr_left
      intro b hb'
      exact (asciiChar_spec b (isWsByte_ascii b (hb b hb'))).2.1
    · intro c hc
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hc
      exact (asciiChar_spec b (isWsByte_ascii b (hb b hb'))).1
  · intro c hc
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hc
    rw [(asciiChar_spec b (isWsByte_ascii b (hb b hb'))).2.2.1]
    exact hb b hb'

/-- Cutting whitespace bytes off both ends of a text does not change what `trimWs` gives. -/
theorem trimWs_extract (bs : ByteArray) (h : bs.IsValidUTF8) (i j : Nat) (hij : i ≤ j)
    (hjn : j ≤ bs.size) (hpre : (segB bs 0 i).all isWsByte = true)
    (hpost : (segB bs j bs.size).all isWsByte = true) (hv : (bs.extract i j).IsValidUTF8) :
    trimWs (String.ofByteArray bs h) = trimWs (String.ofByteArray (bs.extract i j) hv) := by
  have hs : String.ofByteArray bs h = String.ofList ((segB bs 0 i).map asciiChar ++
      (String.ofByteArray (bs.extract i j) hv).toList ++ (segB bs j bs.size).map asciiChar) := by
    apply String.toByteArray_inj.mp
    rw [String.toByteArray_ofList, List.utf8Encode_append, List.utf8Encode_append,
      (ws_bytes _ hpre).1, (ws_bytes _ hpost).1, String.utf8Encode_toList]
    show bs = _ ++ bs.extract i j ++ _
    have he : bs.extract i j = (segB bs i j).toByteArray := by
      rw [← data_extract_eq, toByteArray_toList]
    have ha : ∀ a b c : List UInt8,
        a.toByteArray ++ b.toByteArray ++ c.toByteArray = (a ++ b ++ c).toByteArray := by
      intro a b c; apply ByteArray.ext; simp
    rw [he, ha, ← segB_append bs (Nat.zero_le i) hij, ← segB_append bs (Nat.zero_le j) hjn,
      segB_all, toByteArray_toList]
  have hp := trimWs_pad _ (String.ofByteArray (bs.extract i j) hv).toList _
    (ws_bytes _ hpre).2 (ws_bytes _ hpost).2
  rw [String.ofList_toList] at hp
  exact (congrArg trimWs hs).trans hp

/-- The list-based reader on the text without the whitespace around it: the ends found by
`skipWs` and `skipWsEnd` are checked, and the text between them is checked to be UTF-8. Reads
what the list-based reader reads on the whole text (`trimmedReader_eq`). -/
def trimmedReader (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    Bool × Except String PackedRecord :=
  let n := bs.size
  let i := skipWs bs n 0
  let j := skipWsEnd bs n n
  if i ≤ j ∧ j ≤ n ∧ allBytes isWsByte bs i 0 = true ∧ allBytes isWsByte bs (n - j) j = true then
    if hv : (bs.extract i j).IsValidUTF8 then
      readerSpec label (String.ofByteArray (bs.extract i j) hv)
    else readerSpec label (String.ofByteArray bs h)
  else readerSpec label (String.ofByteArray bs h)

/-- `trimmedReader` reads what the list-based reader reads. -/
theorem trimmedReader_eq (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    trimmedReader label bs h = readerSpec label (String.ofByteArray bs h) := by
  unfold trimmedReader
  simp only []
  split
  · rename_i hc
    obtain ⟨hij, hjn, hpre, hpost⟩ := hc
    split
    · rename_i hv
      apply readerSpec_congr
      refine (trimWs_extract bs h _ _ hij hjn ?_ ?_ hv).symm
      · rw [← allBytes_seg _ _ (Nat.zero_le _) (Nat.le_trans hij hjn), Nat.sub_zero]; exact hpre
      · rw [← allBytes_seg _ _ hjn (Nat.le_refl _)]; exact hpost
    · rfl
  · rfl

/-! ## The reader -/

/-- `looksHex` on the trimmed text does not see the replacement. -/
theorem looksHex_trim_subst (s : String) :
    looksHex (trimWs (String.ofList (s.toList.map substChar))) = looksHex (trimWs s) := by
  rw [trimWs_map, looksHex_map, String.ofList_toList, String.ofList_toList]

/-- The length of the trimmed text does not see the replacement. -/
theorem length_trim_subst (s : String) :
    (trimWs (String.ofList (s.toList.map substChar))).length = (trimWs s).length := by
  rw [trimWs_map, String.length_ofList, List.length_map, String.ofList_toList,
    String.length_toList]

/-- Read one share from the bytes of any text without a list as long as the text. Returns what
`looksHex` and `decodeShare` return (`decodeUtf8_eq`).

Short text goes to the list-based reader. In longer text, every character that is not ASCII is
replaced by `~` and the result is read by `decodeAscii`: for hex text that is the answer
(`decodeShare_subst`). Text that is not hex is too long to be a word share if its trimmed part
has more than `maxWordShareChars` characters (the replaced text has as many); shorter than
that, the trimmed part goes to the list-based reader (`trimmedReader`). -/
def decodeUtf8 (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    Bool × Except String PackedRecord :=
  if bs.size ≤ smallText then readerSpec label (String.ofByteArray bs h) else
  let b := substBytes bs
  match decodeAscii label b with
  | some (true, e) => (true, e)
  | some (false, _) =>
    let n := b.size
    let i := skipWs b n 0
    let j := skipWsEnd b n n
    if (decide (i < j) && decide (j ≤ n) && allBytes isWsByte b i 0 &&
        allBytes isWsByte b (n - j) j && !isWsByte (b.get! i) && !isWsByte (b.get! (j - 1)) &&
        decide (j - i > maxWordShareChars)) = true then
      (false, .error s!"{label}: too long to be a word share")
    else trimmedReader label bs h
  | none => trimmedReader label bs h

/-- **`decodeUtf8` reads what `decodeShare` reads.** For the bytes of any text, it returns
whether the text is in the hex form (`looksHex`), and the packed record `decodeShare` returns,
or the same error. -/
theorem decodeUtf8_eq (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    decodeUtf8 label bs h = readerSpec label (String.ofByteArray bs h) := by
  unfold decodeUtf8
  split
  · rfl
  simp only []
  generalize hs : String.ofByteArray bs h = s
  have hbs : bs = s.toUTF8 := by rw [← hs]; rfl
  have hb : substBytes bs = (String.ofList (s.toList.map substChar)).toUTF8 := by
    rw [hbs]; exact substBytes_toUTF8 s
  have hT := trimmedReader_eq label bs h
  rw [hs] at hT
  rw [hT, hb]
  generalize hs' : String.ofList (s.toList.map substChar) = s'
  have hasc : ∀ b ∈ s'.toUTF8.data.toList, b < 128 := by
    rw [← hs', ← hb]; exact substBytes_ascii bs
  have hlook : looksHex (trimWs s') = looksHex (trimWs s) := by
    rw [← hs']; exact looksHex_trim_subst s
  have hlen : (trimWs s').length = (trimWs s).length := by
    rw [← hs']; exact length_trim_subst s
  split
  · rename_i e heq
    obtain ⟨hr1, h2⟩ := Prod.mk.inj (decodeAscii_eq label s' _ heq)
    have h1 : looksHex (trimWs s) = true := by
      rw [← hlook]; exact hr1.symm
    have h3 : decodeShare label s' = decodeShare label s := by
      have := decodeShare_subst label s.toList (by rw [String.ofList_toList]; exact h1)
      rw [String.ofList_toList, hs'] at this
      exact this
    rw [readerSpec, h1, h2, h3]
  · rename_i e heq
    obtain ⟨hr1, _⟩ := Prod.mk.inj (decodeAscii_eq label s' _ heq)
    have h1 : looksHex (trimWs s) = false := by
      rw [← hlook]; exact hr1.symm
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨⟨hij, hjn⟩, hpre⟩, hpost⟩, hbi⟩, hbj⟩, hlong⟩ := hc
      generalize skipWs s'.toUTF8 s'.toUTF8.size 0 = i at hij hpre hbi hlong
      generalize skipWsEnd s'.toUTF8 s'.toUTF8.size s'.toUTF8.size = j at hij hjn hpost hbj hlong
      have hpre' : (segB s'.toUTF8 0 i).all isWsByte = true := by
        rw [← allBytes_seg _ _ (Nat.zero_le _) (by omega), Nat.sub_zero]; exact hpre
      have hpost' : (segB s'.toUTF8 j s'.toUTF8.size).all isWsByte = true := by
        rw [← allBytes_seg _ _ hjn (Nat.le_refl _)]; exact hpost
      obtain ⟨htrim, _⟩ := trimWs_seg s' i j hasc hij hjn hpre' hpost' hbi hbj
      have h2 : (trimWs s).length > maxWordShareChars := by
        rw [← hlen, htrim, String.length_ofList, seg, List.length_map, length_segB _ hjn]
        exact hlong
      rw [readerSpec, h1, decodeShare_tooLong label s h1 h2]
      rfl
    · rfl
  · rfl

/-- The reader for text that is not a well-formed hex share: `decodeAscii` for ASCII text,
`decodeUtf8` for the rest. -/
def decodeOther (label : String) (s : String) : Bool × Except String PackedRecord :=
  match decodeAscii label s.toUTF8 with
  | some r => r
  | none => decodeUtf8 label s.toUTF8 s.isValidUTF8

/-- `decodeOther` reads what `decodeShare` reads, packed. -/
theorem decodeOther_eq (label s : String) : decodeOther label s = readerSpec label s := by
  unfold decodeOther
  split
  · rename_i r h; exact decodeAscii_eq label s r h
  · exact decodeUtf8_eq label s.toUTF8 s.isValidUTF8

/-- Read one share, hex or words, into a packed record, and say whether it is in the hex form.
Every text is read from its bytes; only text that is short once trimmed goes through the lists
of `decodeShare`. Returns
exactly what `looksHex` and `decodeShare` return, the record packed (`decodePackedForm_eq`). -/
def decodePackedForm (label : String) (s : String) : Bool × Except String PackedRecord :=
  decodeFormWith decodeOther label s

/-- Read one share, hex or words, into a packed record. Returns exactly what `decodeShare`
returns, packed (`decodePacked_eq`). -/
def decodePacked (label : String) (s : String) : Except String PackedRecord :=
  (decodePackedForm label s).2

/-- **`decodePackedForm` reads what `decodeShare` reads, packed.** For every label and text, it
returns whether the text is in the hex form (`looksHex`), and the packed record of the record
`decodeShare` returns, or the same error. -/
theorem decodePackedForm_eq (label s : String) :
    decodePackedForm label s = (looksHex (trimWs s), (decodeShare label s).map packRecord) :=
  decodeFormWith_eq decodeOther decodeOther_eq label s

/-- **`decodePacked` reads what `decodeShare` reads, packed.** For every label and text,
`decodePacked` returns the packed record of the record `decodeShare` returns, or the same
error. -/
theorem decodePacked_eq (label s : String) :
    decodePacked label s = (decodeShare label s).map packRecord := by
  rw [decodePacked, decodePackedForm_eq]

/-- `decodePackedForm` on the UTF-8 bytes of the text: what the executable calls, so that the
text is never copied into a `String` (`decodeBytes_eq`). Only short text is made into a string,
for `decodeShare`. -/
def decodeBytes (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    Bool × Except String PackedRecord :=
  decodeFormB (fun _ =>
    match decodeAscii label bs with
    | some r => r
    | none => decodeUtf8 label bs h) label bs

/-- **`decodeBytes` is `decodePackedForm` on the text with those bytes**, so it returns what
`looksHex` and `decodeShare` return for that text. -/
theorem decodeBytes_eq (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    decodeBytes label bs h = readerSpec label (String.ofByteArray bs h) := by
  rw [readerSpec, ← decodePackedForm_eq]
  rfl

/-- Whether the text with these bytes is in the hex form: `looksHex` on the trimmed text, read
from the bytes (`looksHexFast_eq`). ASCII text is looked at directly (the ends found by `skipWs`
and `skipWsEnd` are checked); for any other text the reader says it. Used to decide how a file
is cut into shares. -/
def looksHexFast (bs : ByteArray) (h : bs.IsValidUTF8) : Bool :=
  let n := bs.size
  let i := skipWs bs n 0
  let j := skipWsEnd bs n n
  if (allBytes (· < 128) bs n 0 && decide (i < j) && decide (j ≤ n) && allBytes isWsByte bs i 0 &&
      allBytes isWsByte bs (n - j) j && !isWsByte (bs.get! i) && !isWsByte (bs.get! (j - 1)))
      = true then
    !allBytes (· != 45) bs (j - i) i && allBytes (fun b => !isWsByte b) bs (j - i) i
  else (decodeBytes "" bs h).1

/-- **`looksHexFast` is `looksHex` on the trimmed text.** -/
theorem looksHexFast_eq (bs : ByteArray) (h : bs.IsValidUTF8) :
    looksHexFast bs h = looksHex (trimWs (String.ofByteArray bs h)) := by
  unfold looksHexFast
  simp only []
  split
  · rename_i hc
    generalize hs : String.ofByteArray bs h = s
    have hbs : bs = s.toUTF8 := by rw [← hs]; rfl
    subst hbs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨hA, hij⟩, hjn⟩, hpre⟩, hpost⟩, hbi⟩, hbj⟩ := hc
    generalize skipWs s.toUTF8 s.toUTF8.size 0 = i at hij hpre hbi
    generalize skipWsEnd s.toUTF8 s.toUTF8.size s.toUTF8.size = j at hij hjn hpost hbj
    have hasc : ∀ b ∈ s.toUTF8.data.toList, b < 128 := by
      have := allBytes_seg (· < 128) s.toUTF8 (Nat.zero_le _) (Nat.le_refl s.toUTF8.size)
      rw [Nat.sub_zero, hA, segB_all] at this
      intro b hb
      simpa using List.all_eq_true.mp this.symm b hb
    have hpre' : (segB s.toUTF8 0 i).all isWsByte = true := by
      rw [← allBytes_seg _ _ (Nat.zero_le _) (by omega), Nat.sub_zero]; exact hpre
    have hpost' : (segB s.toUTF8 j s.toUTF8.size).all isWsByte = true := by
      rw [← allBytes_seg _ _ hjn (Nat.le_refl _)]; exact hpost
    obtain ⟨htrim, _⟩ := trimWs_seg s i j hasc hij hjn hpre' hpost' hbi hbj
    have hlook := looksHex_ascii (segB s.toUTF8 i j) (fun b hb => hasc b (mem_segB hb))
    rw [← allBytes_seg _ _ (Nat.le_of_lt hij) hjn, ← allBytes_seg _ _ (Nat.le_of_lt hij) hjn]
      at hlook
    rw [htrim]
    exact hlook.symm
  · rw [decodeBytes_eq]; rfl

end QedShare.Cli
