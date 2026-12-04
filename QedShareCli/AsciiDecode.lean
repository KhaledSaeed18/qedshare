import QedShareCli.FastDecode

/-!
# Reading any ASCII share text from its bytes

`decodePackedForm` (in `FastDecode`) reads well-formed hex shares from their bytes and hands
everything else to the list-based `decodeShare`: a share that is cut short, has a character that
is not a hex digit, or is written in upper case. For a share of a 1 MiB secret that costs about
100 MB.

`decodeAscii` reads any text made of ASCII bytes without a list as long as the text. It follows
`decodeShare`: trim, decide between hex and words, check the length, count the `-`, cut at them,
decode the fields. Every field is hex-decoded straight from the bytes into a byte array; a field
other than the payload that is too long to be valid is not decoded at all (`clip`).
`decodeAscii_eq` proves that it returns exactly what `decodeShare` returns.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-! ## ASCII bytes and characters -/

/-- The character with code `b`. For `b < 128` its UTF-8 encoding is the byte `b`. -/
def asciiChar (b : UInt8) : Char := Char.ofNat b.toNat

/-- What `asciiChar` does on ASCII bytes. -/
theorem asciiChar_spec : ∀ b : UInt8, b < 128 →
    (asciiChar b).val.toNat ≤ 0x7f ∧ (asciiChar b).toUInt8 = b ∧
      (asciiChar b).isWhitespace = isWsByte b ∧ ((asciiChar b = '-') ↔ b = 45) := by
  decide

/-- Bytes `x` to `y` of the array, as a list. -/
def segB (bs : ByteArray) (x y : Nat) : List UInt8 := (bs.data.toList.take y).drop x

/-- Bytes `x` to `y` of the array, as characters. -/
def seg (bs : ByteArray) (x y : Nat) : List Char := (segB bs x y).map asciiChar

/-- Positions `x` to `z` of a list are positions `x` to `y`, then `y` to `z`. -/
theorem take_drop_split {α : Type} (L : List α) {x y z : Nat} (h1 : x ≤ y) (h2 : y ≤ z) :
    (L.take z).drop x = (L.take y).drop x ++ (L.take z).drop y := by
  have hy : L.take y = (L.take z).take y := by rw [List.take_take, Nat.min_eq_left h2]
  rw [hy]
  generalize L.take z = M
  conv => lhs; rw [← List.take_append_drop y M]
  rw [List.drop_append]
  congr 1
  by_cases hl : y ≤ M.length
  · rw [List.length_take, Nat.min_eq_left hl, Nat.sub_eq_zero_of_le h1, List.drop_zero]
  · have hn : M.drop y = [] := List.drop_eq_nil_of_le (by omega)
    simp [hn]

/-- A segment is two adjacent segments. -/
theorem segB_append (bs : ByteArray) {x y z : Nat} (h1 : x ≤ y) (h2 : y ≤ z) :
    segB bs x z = segB bs x y ++ segB bs y z :=
  take_drop_split _ h1 h2

@[inherit_doc segB_append]
theorem seg_append (bs : ByteArray) {x y z : Nat} (h1 : x ≤ y) (h2 : y ≤ z) :
    seg bs x z = seg bs x y ++ seg bs y z := by
  simp [seg, segB_append bs h1 h2]

/-- The whole array as a segment. -/
theorem segB_all (bs : ByteArray) : segB bs 0 bs.size = bs.data.toList := by
  obtain ⟨data⟩ := bs
  show (data.toList.take data.size).drop 0 = data.toList
  rw [List.drop_zero, List.take_of_length_le (by simp)]

/-- A slice of the array is a segment. -/
theorem data_extract_eq (bs : ByteArray) (x y : Nat) :
    (bs.extract x y).data.toList = segB bs x y := by
  simp [segB, ByteArray.data_extract]
  rw [List.drop_take]

/-- Reading bytes `x` to `y` one by one gives the segment. -/
theorem map_get!_seg (bs : ByteArray) {x y : Nat} (h1 : x ≤ y) (h2 : y ≤ bs.size) :
    (List.range' x (y - x)).map bs.get! = segB bs x y := by
  obtain ⟨data⟩ := bs
  have h2' : y ≤ data.size := h2
  apply List.ext_getElem
  · simp [segB]; omega
  · intro i hi1 hi2
    have hi : x + i < data.size := by simp at hi1; omega
    simp [segB, ByteArray.get!, hi]

/-- The segment of one position is the byte there. -/
theorem segB_one (bs : ByteArray) {x : Nat} (h : x < bs.size) :
    segB bs x (x + 1) = [bs.get! x] := by
  rw [← map_get!_seg bs (Nat.le_succ x) h, show x.succ - x = 1 by omega]
  rfl

/-! ## Loops over a range of bytes -/

/-- `allBytes` on a segment. -/
theorem allBytes_seg (p : UInt8 → Bool) (bs : ByteArray) {x y : Nat} (h1 : x ≤ y)
    (h2 : y ≤ bs.size) : allBytes p bs (y - x) x = (segB bs x y).all p := by
  rw [allBytes_eq, map_get!_seg bs h1 h2]

/-- A string whose bytes are all ASCII is the string of those bytes as characters. -/
theorem ofList_seg (s : String) (h : s.toUTF8.data.toList.all (· < 128) = true) :
    s = String.ofList (seg s.toUTF8 0 s.toUTF8.size) := by
  apply String.toByteArray_inj.mp
  have hb : ∀ b ∈ s.toUTF8.data.toList, b < 128 := by
    intro b hb; simpa using List.all_eq_true.mp h b hb
  rw [String.toByteArray_ofList, utf8Encode_ascii]
  · rw [seg, segB_all, List.map_map]
    have : s.toUTF8.data.toList.map (Char.toUInt8 ∘ asciiChar) = s.toUTF8.data.toList := by
      conv => rhs; rw [← List.map_id s.toUTF8.data.toList]
      apply List.map_congr_left
      intro b hb'
      exact (asciiChar_spec b (hb b hb')).2.1
    rw [this, toByteArray_toList]
    rfl
  · intro c hc
    rw [seg, segB_all] at hc
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hc
    exact (asciiChar_spec b (hb b hb')).1

/-! ## Hex digits from bytes -/

/-- Read `n` pairs of hex digits from position `i` into `acc`; `none` at a byte that is not a
hex digit. -/
def unhexAll (bs : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | n + 1, i, acc =>
    match hexAt bs i with
    | some b => unhexAll bs n (i + 2) (acc.push b)
    | none => none

/-- Text with an odd number of characters is not hex. -/
theorem hexDecode_odd (l : List Char) (h : l.length % 2 = 1) : Hex.decode l = none := by
  induction l using Hex.decode.induct with
  | case1 => simp at h
  | case2 hi lo rest ih =>
    have hr : Hex.decode rest = none := ih (by simp at h; omega)
    simp only [Hex.decode, hr]
    cases Hex.undigit hi <;> cases Hex.undigit lo <;> rfl
  | case3 c => rfl

/-- `unhexAll` is `Hex.decode` on the bytes it reads, as characters. -/
theorem unhexAll_eq (bs : ByteArray) (n i : Nat) (acc : ByteArray) :
    unhexAll bs n i acc
      = (Hex.decode (((List.range' i (2 * n)).map bs.get!).map asciiChar)).map
          fun l => acc ++ l.toByteArray := by
  induction n generalizing i acc with
  | zero =>
    simp [unhexAll, Hex.decode]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range'_succ, List.range'_succ,
      show i + 1 + 1 = i + 2 from rfl]
    simp only [unhexAll, hexAt, List.map_cons, Hex.decode, ih]
    generalize Hex.decode (((List.range' (i + 2) (2 * n)).map bs.get!).map asciiChar) = d
    show (match (do
        let h ← Hex.undigit (asciiChar (bs.get! i))
        let l ← Hex.undigit (asciiChar (bs.get! (i + 1)))
        pure (h <<< 4 ||| l) : Option UInt8) with
      | some b => d.map fun (l : List UInt8) => acc.push b ++ l.toByteArray
      | none => none) = _
    cases Hex.undigit (asciiChar (bs.get! i)) with
    | none => rfl
    | some h =>
      cases Hex.undigit (asciiChar (bs.get! (i + 1))) with
      | none => rfl
      | some l =>
        cases d with
        | none => rfl
        | some rest =>
          show some _ = some _
          congr 1
          apply ByteArray.ext
          simp

/-! ## Decoding the fields, with the payload as a byte array -/

/-- The bytes of a hex field, as a byte array. -/
def hexB (f : List Char) : Option ByteArray := (Hex.decode f).map List.toByteArray

/-- `decodeFields` on fields that are already hex-decoded into byte arrays, giving a packed
record (`fieldsPacked_eq`). Only the payload stays an array; the other fields are short in any
share, and are looked at as lists like in `decodeFields`. -/
def fieldsPacked (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    Except DecodeError PackedRecord :=
  match sid.bind (fun b => fromBytes4 b.data.toList), kk.map (·.data.toList),
      xx.map (·.data.toList), pl, tk.map (·.data.toList),
      cc.bind (fun b => fromBytes4 b.data.toList) with
  | some setId, some [k], some [x], some payload, some token, some crc =>
    if token.length ≠ tokenLen f then .error .badField
    else
      let p : PackedRecord := ⟨setId, k, ⟨x⟩, f, token.map GF256.mk, payload⟩
      if checksumPacked p = crc then .ok p else .error .badChecksum
  | _, _, _, _, _, _ => .error .badField

/-- `decodeChars` after the text is cut into its tag `t` and the other fields, hex-decoded
(`tagged_eq`). -/
def decodeTagged (t : List Char) (ds : List (Option ByteArray)) :
    Except DecodeError PackedRecord :=
  match ds with
  | [sid, kk, xx, pl, cc] =>
    match fmtOfTag t with
    | none => .error .unknownTag
    | some .v3 => .error .badLayout
    | some f => fieldsPacked f sid kk xx pl (hexB []) cc
  | [sid, kk, xx, pl, tk, cc] =>
    match fmtOfTag t with
    | none => .error .unknownTag
    | some .v3 => fieldsPacked .v3 sid kk xx pl tk cc
    | some _ => .error .badLayout
  | _ => .error .badLayout

/-- The list of a byte array made from a list is that list. -/
theorem toList_toByteArray (l : List UInt8) : l.toByteArray.data.toList = l := by
  simp

/-- `fieldsPacked` on the hex-decoded fields is `decodeFields`, packed. -/
theorem fieldsPacked_eq (f : Fmt) (sid kk xx pl tk cc : List Char) :
    fieldsPacked f (hexB sid) (hexB kk) (hexB xx) (hexB pl) (hexB tk) (hexB cc)
      = (decodeFields f sid kk xx pl tk cc).map packRecord := by
  unfold fieldsPacked decodeFields hexB
  simp only [Option.bind_map, Option.map_map, Function.comp_def, toList_toByteArray,
    Option.map_id', Option.bind_eq_bind]
  generalize (Hex.decode sid).bind (fun x => fromBytes4 x) = a
  generalize (Hex.decode cc).bind (fun x => fromBytes4 x) = g
  generalize Hex.decode kk = b
  generalize Hex.decode xx = c
  generalize Hex.decode pl = d
  generalize Hex.decode tk = e
  cases a with
  | none => rfl
  | some setId =>
  rcases b with _ | _ | ⟨k, _ | ⟨_, _⟩⟩
  case none => rfl
  case some.nil => rfl
  case some.cons.cons => rfl
  rcases c with _ | _ | ⟨x, _ | ⟨_, _⟩⟩
  case none => rfl
  case some.nil => rfl
  case some.cons.cons => rfl
  cases d with
  | none => rfl
  | some payload =>
  cases e with
  | none => rfl
  | some token =>
  cases g with
  | none => rfl
  | some crc =>
  have hp : (⟨setId, k, ⟨x⟩, f, token.map GF256.mk, payload.toByteArray⟩ : PackedRecord)
      = packRecord ⟨setId, k, ⟨⟨x⟩, payload.map GF256.mk⟩, f, token.map GF256.mk⟩ := by
    simp only [packRecord, List.map_map, Function.comp_def, List.map_id']
    congr 1
    apply ByteArray.ext
    simp
  show (if token.length ≠ tokenLen f then _ else _) = _
  simp only [hp, checksumPacked_eq, record_packRecord]
  by_cases ht : token.length ≠ tokenLen f
  · simp only [ne_eq, ht, not_false_eq_true, ↓reduceIte]; rfl
  · have ht' : token.length = tokenLen f := Decidable.of_not_not ht
    simp only [ne_eq, ht', not_true_eq_false, ↓reduceIte]
    split <;> rfl

/-- `decodeTagged` on the tag and the hex-decoded other fields is `decodeChars`, packed. -/
theorem decodeTagged_eq (cs t : List Char) (fs : List (List Char)) (h : splitDash cs = t :: fs) :
    decodeTagged t (fs.map hexB) = (decodeChars cs).map packRecord := by
  unfold decodeChars decodeTagged
  rw [h]
  rcases fs with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, fs⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil =>
    simp only [List.map]
    cases fmtOfTag t with
    | none => rfl
    | some f => cases f <;> first | rfl | exact fieldsPacked_eq _ _ _ _ _ _ _
  case cons.cons.cons.cons.cons.cons.nil =>
    simp only [List.map]
    cases fmtOfTag t with
    | none => rfl
    | some f => cases f <;> first | rfl | exact fieldsPacked_eq _ _ _ _ _ _ _
  all_goals rfl

/-! ## Trimming -/

/-- `trimWs` removes the whitespace around text that starts and ends with other characters. -/
theorem trimWs_sandwich (pre m post : List Char) (hne : m ≠ [])
    (hh : ∀ c ∈ m.head?, c.isWhitespace = false) (hl : ∀ c ∈ m.getLast?, c.isWhitespace = false)
    (hpre : ∀ c ∈ pre, c.isWhitespace = true) (hpost : ∀ c ∈ post, c.isWhitespace = true) :
    trimWs (String.ofList (pre ++ m ++ post)) = String.ofList m := by
  have h1 : (pre ++ m ++ post).dropWhile Char.isWhitespace = m ++ post := by
    rw [List.append_assoc, List.dropWhile_append_of_pos (by simpa using hpre)]
    cases m with
    | nil => exact absurd rfl hne
    | cons a l => simp [hh a (by simp)]
  have h2 : (m.reverse).dropWhile Char.isWhitespace = m.reverse :=
    dropWhile_of_head _ _ (by rw [List.head?_reverse]; exact hl)
  rw [trimWs, String.toList_ofList, h1, List.reverse_append,
    List.dropWhile_append_of_pos (by simpa using hpost), h2, List.reverse_reverse]

/-- `decodeShare` only looks at the trimmed text. -/
theorem decodeShare_of_trimWs (label s : String) (m : List Char)
    (h : trimWs s = String.ofList m) (hm : trimWs (String.ofList m) = String.ofList m) :
    decodeShare label s = decodeShare label (String.ofList m) := by
  simp only [decodeShare, h, hm]

/-! ## Segments of ASCII bytes -/

/-- The bytes of a segment are bytes of the array. -/
theorem mem_segB {bs : ByteArray} {x y : Nat} {b : UInt8} (h : b ∈ segB bs x y) :
    b ∈ bs.data.toList :=
  List.mem_of_mem_take (List.mem_of_mem_drop h)

/-- The length of a segment. -/
theorem length_segB (bs : ByteArray) {x y : Nat} (h : y ≤ bs.size) :
    (segB bs x y).length = y - x := by
  obtain ⟨data⟩ := bs
  have h' : y ≤ data.size := h
  simp only [segB, List.length_drop, List.length_take, Array.length_toList]
  omega

/-- A `-` among ASCII characters is a byte 45. -/
theorem contains_dash_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 128) :
    (l.map asciiChar).contains '-' = !l.all (· != 45) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := (asciiChar_spec b (h b (by simp))).2.2.2
    rw [List.map_cons, List.contains_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      List.all_cons]
    by_cases hb45 : b = 45
    · subst hb45; rfl
    · have hc : ¬ '-' = asciiChar b := fun hc => hb45 (hb.mp hc.symm)
      have e1 : ('-' == asciiChar b) = false := beq_eq_false_iff_ne.mpr hc
      have e2 : (b != 45) = true := bne_iff_ne.mpr hb45
      rw [e1, e2]
      rfl

/-- Whitespace among ASCII characters is a whitespace byte. -/
theorem any_ws_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 128) :
    (l.map asciiChar).any Char.isWhitespace = !l.all fun b => !isWsByte b := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := (asciiChar_spec b (h b (by simp))).2.2.1
    rw [List.map_cons, List.any_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      List.all_cons, hb]
    cases isWsByte b <;> rfl

/-- Whether ASCII text looks like a hex share, read from its bytes. -/
theorem looksHex_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 128) :
    looksHex (String.ofList (l.map asciiChar))
      = (!l.all (· != 45) && l.all fun b => !isWsByte b) := by
  simp only [looksHex, String.toList_ofList, contains_dash_ascii l h, any_ws_ascii l h,
    Bool.not_not]

/-- The trimmed text of an ASCII string, as a segment of its bytes: whitespace before `i` and
from `j` on, other bytes at `i` and `j − 1`. -/
theorem trimWs_seg (s : String) (i j : Nat)
    (hasc : ∀ b ∈ s.toUTF8.data.toList, b < 128) (hij : i < j) (hjn : j ≤ s.toUTF8.size)
    (hpre : (segB s.toUTF8 0 i).all isWsByte = true)
    (hpost : (segB s.toUTF8 j s.toUTF8.size).all isWsByte = true)
    (hi : isWsByte (s.toUTF8.get! i) = false) (hj : isWsByte (s.toUTF8.get! (j - 1)) = false) :
    trimWs s = String.ofList (seg s.toUTF8 i j) ∧
      trimWs (String.ofList (seg s.toUTF8 i j)) = String.ofList (seg s.toUTF8 i j) := by
  generalize hbs : s.toUTF8 = bs at *
  have hs : s = String.ofList (seg bs 0 bs.size) := by
    rw [← hbs]; exact ofList_seg s (by rw [hbs]; exact List.all_eq_true.mpr (by simpa using hasc))
  have hws : ∀ {x y : Nat}, (segB bs x y).all isWsByte = true →
      ∀ c ∈ seg bs x y, c.isWhitespace = true := by
    intro x y h c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    rw [(asciiChar_spec b (hasc b (mem_segB hb))).2.2.1]
    exact List.all_eq_true.mp h b hb
  have hhead : seg bs i j = asciiChar (bs.get! i) :: seg bs (i + 1) j := by
    rw [seg_append bs (Nat.le_succ i) hij, seg, segB_one bs (by omega)]; rfl
  have hlast : seg bs i j = seg bs i (j - 1) ++ [asciiChar (bs.get! (j - 1))] := by
    rw [seg_append bs (show i ≤ j - 1 by omega) (Nat.sub_le j 1)]
    congr 1
    have := segB_one bs (show j - 1 < bs.size by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [seg, this]; rfl
  have hci : (asciiChar (bs.get! i)).isWhitespace = false := by
    rw [(asciiChar_spec _ (hasc _ (mem_segB (by rw [segB_one bs (show i < bs.size by omega)]; simp)))).2.2.1]
    exact hi
  have hcj : (asciiChar (bs.get! (j - 1))).isWhitespace = false := by
    rw [(asciiChar_spec _ (hasc _ (mem_segB
      (by rw [segB_one bs (show j - 1 < bs.size by omega)]; simp)))).2.2.1]
    exact hj
  have hh : ∀ c ∈ (seg bs i j).head?, c.isWhitespace = false := by
    intro c hc; rw [hhead] at hc; simp at hc; rw [← hc]; exact hci
  have hl : ∀ c ∈ (seg bs i j).getLast?, c.isWhitespace = false := by
    intro c hc; rw [hlast] at hc; simp at hc; rw [← hc]; exact hcj
  refine ⟨?_, trimWs_ofList _ hh hl⟩
  rw [hs, seg_append bs (Nat.zero_le i) (show i ≤ bs.size by omega),
    seg_append bs (Nat.le_of_lt hij) hjn, ← List.append_assoc]
  exact trimWs_sandwich _ _ _ (by rw [hhead]; simp) hh hl (hws hpre) (hws hpost)

/-! ## The fields of a hex share -/

/-- How many of the `n` bytes from position `i` satisfy `p`, added to `acc`. -/
def countBytes (p : UInt8 → Bool) (bs : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc => countBytes p bs n (i + 1) (if p (bs.get! i) then acc + 1 else acc)

/-- `countBytes` is `List.countP` on the bytes it reads. -/
theorem countBytes_eq (p : UInt8 → Bool) (bs : ByteArray) (n i acc : Nat) :
    countBytes p bs n i acc = acc + ((List.range' i n).map bs.get!).countP p := by
  induction n generalizing i acc with
  | zero => simp [countBytes]
  | succ n ih =>
    simp only [countBytes, ih, List.range'_succ, List.map_cons, List.countP_cons]
    split <;> omega

/-- `countBytes` on a segment. -/
theorem countBytes_seg (p : UInt8 → Bool) (bs : ByteArray) {x y : Nat} (h1 : x ≤ y)
    (h2 : y ≤ bs.size) : countBytes p bs (y - x) x 0 = (segB bs x y).countP p := by
  rw [countBytes_eq, map_get!_seg bs h1 h2, Nat.zero_add]

/-- Text has one field more than it has `-`. -/
theorem length_splitDash (cs : List Char) : (splitDash cs).length = cs.count '-' + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = '-'
    · subst h; simp [splitDash, ih]
    · rw [splitDash_cons_of_ne _ _ h]
      have hne := splitDash_ne_nil cs
      cases hX : splitDash cs with
      | nil => exact absurd hX hne
      | cons f fs =>
        rw [hX] at ih
        simp only [List.count_cons, beq_iff_eq, h, ↓reduceIte, Nat.add_zero, ← ih]
        rfl

/-- The `-` among ASCII characters are the bytes 45. -/
theorem count_dash_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 128) :
    (l.map asciiChar).count '-' = l.countP (· == 45) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := (asciiChar_spec b (h b (by simp))).2.2.2
    rw [List.map_cons, List.count_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      List.countP_cons]
    by_cases hb45 : b = 45
    · subst hb45; rfl
    · have hc : ¬ asciiChar b = '-' := fun hc => hb45 (hb.mp hc)
      simp [hc, hb45]

/-- Text that does not have 6 or 7 fields is not a share. -/
theorem decodeChars_badLayout (cs : List Char)
    (h : (splitDash cs).length ≠ 6 ∧ (splitDash cs).length ≠ 7) :
    decodeChars cs = .error .badLayout := by
  unfold decodeChars
  generalize splitDash cs = L at h
  rcases L with _ | ⟨t, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, fs⟩⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons.nil => exact absurd rfl h.1
  case cons.cons.cons.cons.cons.cons.cons.nil => exact absurd rfl h.2
  all_goals rfl

/-- A segment of ASCII bytes other than 45 has no `-`. -/
theorem not_dash_seg (bs : ByteArray) (a b : Nat) (hasc : ∀ c ∈ bs.data.toList, c < 128)
    (hP : (segB bs a b).all (· != 45) = true) : '-' ∉ seg bs a b := by
  intro hc
  obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hc
  have h45 := ((asciiChar_spec c (hasc c (mem_segB hcm))).2.2.2).mp hce
  have := List.all_eq_true.mp hP c hcm
  simp [h45] at this

/-- Check that the positions `ps` are the `-` between `i` and `j`, and give the fields they cut
that range into, as ranges. -/
def cutAt (bs : ByteArray) (j : Nat) : Nat → List Nat → Option (List (Nat × Nat))
  | i, [] => if i ≤ j ∧ allBytes (· != 45) bs (j - i) i = true then some [(i, j)] else none
  | i, p :: ps =>
    if i ≤ p ∧ p < j ∧ bs.get! p = 45 ∧ allBytes (· != 45) bs (p - i) i = true then
      (cutAt bs j (p + 1) ps).map ((i, p) :: ·)
    else none

/-- The ranges `cutAt` gives are the fields of the text, in order. -/
theorem cutAt_eq (bs : ByteArray) (j : Nat) (hasc : ∀ c ∈ bs.data.toList, c < 128)
    (hjn : j ≤ bs.size) (ps : List Nat) (i : Nat) (rs : List (Nat × Nat))
    (h : cutAt bs j i ps = some rs) :
    splitDash (seg bs i j) = rs.map (fun r => seg bs r.1 r.2) ∧
      ∀ r ∈ rs, r.1 ≤ r.2 ∧ r.2 ≤ j := by
  induction ps generalizing i rs with
  | nil =>
    unfold cutAt at h
    split at h
    case isFalse => exact absurd h (by simp)
    rename_i hc
    obtain ⟨hij, hP⟩ := hc
    rw [← Option.some.inj h]
    have hP' : (segB bs i j).all (· != 45) = true := by
      rw [← allBytes_seg _ bs hij hjn]; exact hP
    refine ⟨splitDash_of_not_mem _ (not_dash_seg bs i j hasc hP'), ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨hij, Nat.le_refl _⟩
  | cons p ps ih =>
    unfold cutAt at h
    split at h
    case isFalse => exact absurd h (by simp)
    rename_i hc
    obtain ⟨hip, hpj, h45, hP⟩ := hc
    cases hrec : cutAt bs j (p + 1) ps with
    | none => rw [hrec] at h; exact absurd h (by simp)
    | some rs' =>
      rw [hrec] at h
      rw [← Option.some.inj h]
      obtain ⟨h1, h2⟩ := ih (p + 1) rs' hrec
      have hP' : (segB bs i p).all (· != 45) = true := by
        rw [← allBytes_seg _ bs hip (by omega)]; exact hP
      have hd : seg bs p (p + 1) = ['-'] := by
        rw [seg, segB_one bs (by omega), h45]; rfl
      have hs : seg bs i j = seg bs i p ++ '-' :: seg bs (p + 1) j := by
        rw [seg_append bs hip (Nat.le_of_lt hpj), seg_append bs (Nat.le_succ p) hpj, hd]; rfl
      refine ⟨?_, ?_⟩
      · rw [hs, splitDash_append _ _ (not_dash_seg bs i p hasc hP'), h1]; rfl
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hip, Nat.le_of_lt hpj⟩
        · exact h2 r hr

/-- Loop for `dashes`. -/
def dashesLoop (bs : ByteArray) : Nat → Nat → Array Nat → List Nat
  | 0, _, acc => acc.toList
  | n + 1, p, acc => dashesLoop bs n (p + 1) (if bs.get! p == 45 then acc.push p else acc)

/-- The positions of the bytes 45 between `i` and `j`. Nothing is proven about it: `cutAt`
checks them. -/
def dashes (bs : ByteArray) (i j : Nat) : List Nat := dashesLoop bs (j - i) i #[]

/-- The long field, hex-decoded from the bytes. -/
theorem unhex_seg (bs : ByteArray) (a b : Nat) (hab : a ≤ b) (hbn : b ≤ bs.size) :
    (if (b - a) % 2 = 1 then none
      else unhexAll bs ((b - a) / 2) a (ByteArray.emptyWithCapacity ((b - a) / 2)))
      = hexB (seg bs a b) := by
  by_cases hodd : (b - a) % 2 = 1
  · simp only [hodd, ↓reduceIte, hexB]
    rw [hexDecode_odd _ (by simp [seg, length_segB bs hbn, hodd])]
    rfl
  · simp only [hodd, ↓reduceIte, hexB, unhexAll_eq]
    rw [show 2 * ((b - a) / 2) = b - a by omega, map_get!_seg bs hab hbn]
    show Option.map _ (Hex.decode (seg bs a b)) = _
    congr 1

/-! ## The reader -/

/-- Texts up to this many bytes are read by the list-based reader: lists that short cost
nothing worth saving. -/
def smallText : Nat := 16384

/-- Hex text of `2n` characters decodes to `n` bytes. -/
theorem length_hexDecode (l : List Char) (d : List UInt8) (h : Hex.decode l = some d) :
    l.length = 2 * d.length := by
  induction l using Hex.decode.induct generalizing d with
  | case1 =>
    simp only [Hex.decode, Option.some.injEq] at h
    subst h; rfl
  | case2 hi lo rest ih =>
    simp only [Hex.decode] at h
    cases h1 : Hex.undigit hi with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some x =>
      cases h2 : Hex.undigit lo with
      | none => rw [h1, h2] at h; exact absurd h (by simp)
      | some y =>
        cases h3 : Hex.decode rest with
        | none => rw [h1, h2, h3] at h; exact absurd h (by simp)
        | some r =>
          rw [h1, h2, h3] at h
          have hd : d = (x <<< 4 ||| y) :: r := (Option.some.inj h).symm
          subst hd
          simp only [List.length_cons, ih r h3]
          omega
  | case3 c => exact absurd h (by simp [Hex.decode])

/-- A hex field that is too long for any field but the payload reads as "not hex": every such
field has at most 16 bytes, so the result is the same (`fieldsPacked_clip_sid` and the
following), and no list of a long field is ever built. -/
def clip (o : Option ByteArray) : Option ByteArray :=
  o.bind fun b => if b.size > 16 then none else some b

/-- More than four bytes are not a 32-bit number. -/
theorem fromBytes4_long (l : List UInt8) (h : l.length > 16) : fromBytes4 l = none := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  all_goals first | rfl | exact absurd h (by simp)

/-- A long list has two elements. -/
theorem two_of_long {α : Type} (l : List α) (h : l.length > 16) : ∃ x y r, l = x :: y :: r := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact ⟨x, y, r, rfl⟩

/-- What `clip` does. -/
theorem clip_some (b : ByteArray) :
    clip (some b) = if b.data.toList.length > 16 then none else some b := by
  obtain ⟨data⟩ := b
  show (if data.size > 16 then none else some _) = _
  rw [Array.length_toList]

/-- `fieldsPacked` gives the same for a set-id field that is too long as for one that is not
hex. -/
theorem fieldsPacked_clip_sid (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    fieldsPacked f (clip sid) kk xx pl tk cc = fieldsPacked f sid kk xx pl tk cc := by
  cases sid with
  | none => rfl
  | some b =>
    rw [clip_some]
    split
    · rename_i h
      unfold fieldsPacked
      simp only [Option.bind_some, Option.bind_none, fromBytes4_long _ h]
    · rfl

@[inherit_doc fieldsPacked_clip_sid]
theorem fieldsPacked_clip_cc (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    fieldsPacked f sid kk xx pl tk (clip cc) = fieldsPacked f sid kk xx pl tk cc := by
  cases cc with
  | none => rfl
  | some b =>
    rw [clip_some]
    split
    · rename_i h
      unfold fieldsPacked
      simp only [Option.bind_some, Option.bind_none, fromBytes4_long _ h]
    · rfl

@[inherit_doc fieldsPacked_clip_sid]
theorem fieldsPacked_clip_kk (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    fieldsPacked f sid (clip kk) xx pl tk cc = fieldsPacked f sid kk xx pl tk cc := by
  cases kk with
  | none => rfl
  | some b =>
    rw [clip_some]
    split
    · rename_i h
      obtain ⟨x, y, r, hl⟩ := two_of_long _ h
      unfold fieldsPacked
      simp only [Option.map_some, Option.map_none, hl]
      generalize sid.bind (fun b => fromBytes4 b.data.toList) = a
      cases a <;> rfl
    · rfl

@[inherit_doc fieldsPacked_clip_sid]
theorem fieldsPacked_clip_xx (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    fieldsPacked f sid kk (clip xx) pl tk cc = fieldsPacked f sid kk xx pl tk cc := by
  cases xx with
  | none => rfl
  | some b =>
    rw [clip_some]
    split
    · rename_i h
      obtain ⟨x, y, r, hl⟩ := two_of_long _ h
      unfold fieldsPacked
      simp only [Option.map_some, Option.map_none, hl]
      generalize sid.bind (fun b => fromBytes4 b.data.toList) = a
      generalize kk.map (fun b => b.data.toList) = k
      cases a with
      | none => rfl
      | some _ => rcases k with _ | _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
    · rfl

@[inherit_doc fieldsPacked_clip_sid]
theorem fieldsPacked_clip_tk (f : Fmt) (sid kk xx pl tk cc : Option ByteArray) :
    fieldsPacked f sid kk xx pl (clip tk) cc = fieldsPacked f sid kk xx pl tk cc := by
  cases tk with
  | none => rfl
  | some b =>
    rw [clip_some]
    split
    · rename_i h
      have ht : b.data.toList.length ≠ tokenLen f := by
        cases f <;> simp only [tokenLen] <;> omega
      unfold fieldsPacked
      simp only [Option.map_some, Option.map_none]
      generalize sid.bind (fun b => fromBytes4 b.data.toList) = a
      generalize kk.map (fun b => b.data.toList) = k
      generalize xx.map (fun b => b.data.toList) = x
      generalize cc.bind (fun b => fromBytes4 b.data.toList) = g
      cases a with
      | none => rfl
      | some _ =>
        rcases k with _ | _ | ⟨_, _ | ⟨_, _⟩⟩
        case none => rfl
        case some.nil => rfl
        case some.cons.cons => rfl
        rcases x with _ | _ | ⟨_, _ | ⟨_, _⟩⟩
        case none => rfl
        case some.nil => rfl
        case some.cons.cons => rfl
        cases pl with
        | none => rfl
        | some _ =>
          cases g with
          | none => rfl
          | some _ =>
            show _ = (if _ then _ else _)
            simp only [ne_eq, ht, not_false_eq_true, ↓reduceIte]
    · rfl

/-- Clipping a hex field: none if it has more than 32 characters. -/
theorem clip_hexB (l : List Char) : clip (hexB l) = if l.length > 32 then none else hexB l := by
  unfold hexB
  cases h : Hex.decode l with
  | none => simp [clip]
  | some d =>
    have hlen := length_hexDecode l d h
    rw [Option.map_some, clip_some, toList_toByteArray]
    by_cases hl : l.length > 32
    · have : d.length > 16 := by omega
      simp only [hl, this, ↓reduceIte]
    · have : ¬ d.length > 16 := by omega
      simp only [hl, this, ↓reduceIte]

/-- The payload field `r`, hex-decoded from the bytes. -/
def unhexR (bs : ByteArray) (r : Nat × Nat) : Option ByteArray :=
  if (r.2 - r.1) % 2 = 1 then none
  else unhexAll bs ((r.2 - r.1) / 2) r.1 (ByteArray.emptyWithCapacity ((r.2 - r.1) / 2))

/-- A field `r` other than the payload, hex-decoded from the bytes if it is short enough to
be one. -/
def shortR (bs : ByteArray) (r : Nat × Nat) : Option ByteArray :=
  if r.2 - r.1 > 32 then none else unhexR bs r

/-- `unhexR` is `Hex.decode` on the field. -/
theorem unhexR_eq (bs : ByteArray) (r : Nat × Nat) (h : r.1 ≤ r.2 ∧ r.2 ≤ bs.size) :
    unhexR bs r = hexB (seg bs r.1 r.2) :=
  unhex_seg bs r.1 r.2 h.1 h.2

/-- `shortR` is `Hex.decode` on the field, clipped. -/
theorem shortR_eq (bs : ByteArray) (r : Nat × Nat) (h : r.1 ≤ r.2 ∧ r.2 ≤ bs.size) :
    shortR bs r = clip (hexB (seg bs r.1 r.2)) := by
  rw [clip_hexB, shortR, unhexR_eq bs r h, seg, List.length_map, length_segB bs h.2]

/-- The fields after the tag, hex-decoded from the bytes: the payload in full, the others only
if they are short. -/
def fieldsOf (bs : ByteArray) : List (Nat × Nat) → List (Option ByteArray)
  | [a, b, c, d, e] => [shortR bs a, shortR bs b, shortR bs c, unhexR bs d, shortR bs e]
  | [a, b, c, d, e, f] =>
    [shortR bs a, shortR bs b, shortR bs c, unhexR bs d, shortR bs e, shortR bs f]
  | _ => []

/-- `decodeTagged` gives the same on `fieldsOf` as on the hex-decoded fields. -/
theorem decodeTagged_fieldsOf (bs : ByteArray) (t : List Char) (rs : List (Nat × Nat))
    (h : ∀ r ∈ rs, r.1 ≤ r.2 ∧ r.2 ≤ bs.size) :
    decodeTagged t (fieldsOf bs rs) = decodeTagged t (rs.map fun r => hexB (seg bs r.1 r.2)) := by
  rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨g', rs⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil =>
    simp only [fieldsOf, List.map, shortR_eq bs a (h a (by simp)), shortR_eq bs b (h b (by simp)),
      shortR_eq bs c (h c (by simp)), unhexR_eq bs d (h d (by simp)),
      shortR_eq bs e (h e (by simp)), decodeTagged]
    cases fmtOfTag t with
    | none => rfl
    | some f =>
      cases f <;> first
        | rfl
        | simp only [fieldsPacked_clip_sid, fieldsPacked_clip_kk, fieldsPacked_clip_xx,
            fieldsPacked_clip_cc]
  case cons.cons.cons.cons.cons.cons.nil =>
    simp only [fieldsOf, List.map, shortR_eq bs a (h a (by simp)), shortR_eq bs b (h b (by simp)),
      shortR_eq bs c (h c (by simp)), unhexR_eq bs d (h d (by simp)),
      shortR_eq bs e (h e (by simp)), shortR_eq bs g (h g (by simp)), decodeTagged]
    cases fmtOfTag t with
    | none => rfl
    | some f =>
      cases f <;> first
        | rfl
        | simp only [fieldsPacked_clip_sid, fieldsPacked_clip_kk, fieldsPacked_clip_xx,
            fieldsPacked_clip_tk, fieldsPacked_clip_cc]
  all_goals rfl

/-- A tag has three characters. -/
theorem fmtOfTag_length (t : List Char) (h : t.length ≠ 3) : fmtOfTag t = none := by
  unfold fmtOfTag
  have h1 : ∀ f, t ≠ tag f := by
    intro f hf
    subst hf
    cases f <;> exact h rfl
  simp only [h1, ↓reduceIte]

/-- The tag field `r` as characters, if it has the length of a tag. -/
def tagOf (bs : ByteArray) (r : Nat × Nat) : List Char :=
  if r.2 - r.1 = 3 then (bs.extract r.1 r.2).data.toList.map asciiChar else []

/-- `tagOf` names the same format as the field. -/
theorem fmtOfTag_tagOf (bs : ByteArray) (r : Nat × Nat) (h : r.2 ≤ bs.size) :
    fmtOfTag (tagOf bs r) = fmtOfTag (seg bs r.1 r.2) := by
  unfold tagOf
  split
  · rw [data_extract_eq]; rfl
  · rename_i hne
    rw [fmtOfTag_length (seg bs r.1 r.2) (by rw [seg, List.length_map, length_segB bs h]; exact hne)]
    rfl

/-- `decodeTagged` only looks at the format the tag names. -/
theorem decodeTagged_congr (t t' : List Char) (ds : List (Option ByteArray))
    (h : fmtOfTag t = fmtOfTag t') : decodeTagged t ds = decodeTagged t' ds := by
  unfold decodeTagged
  rw [h]

/-- Read one share from ASCII bytes without a list as long as the text; `none` if the bytes are
not all ASCII (then the caller uses `decodeShare`). What it returns is what `looksHex` and
`decodeShare` return (`decodeAscii_eq`).

It follows `decodeShare`: trim (the ends found by `skipWs` and `skipWsEnd` are checked), decide
between hex and words, check the length, count the `-` (anything but 5 or 6 is not a share), cut
at them (the positions found by `dashes` are checked by `cutAt`), and decode the fields from the
bytes. -/
def decodeAscii (label : String) (bs : ByteArray) : Option (Bool × Except String PackedRecord) :=
  let n := bs.size
  if !allBytes (· < 128) bs n 0 then none else
  if allBytes isWsByte bs n 0 then some (readerSpec label "") else
  let i := skipWs bs n 0
  let j := skipWsEnd bs n n
  if !(decide (i < j) && decide (j ≤ n) && allBytes isWsByte bs i 0 &&
      allBytes isWsByte bs (n - j) j && !isWsByte (bs.get! i) && !isWsByte (bs.get! (j - 1)))
  then none else
  if j - i ≤ smallText then
    let mid := String.ofList ((bs.extract i j).data.toList.map asciiChar)
    some (looksHex mid, (decodeShare label mid).map packRecord)
  else if !(!allBytes (· != 45) bs (j - i) i && allBytes (fun b => !isWsByte b) bs (j - i) i) then
    some (false, .error s!"{label}: too long to be a word share")
  else if j - i > maxShareChars then
    some (true, .error s!"{label}: too long to be a qedshare share (secrets are at most 1 MiB)")
  else
    let d := countBytes (· == 45) bs (j - i) i 0
    if d ≠ 5 ∧ d ≠ 6 then
      some (true, .error s!"{label}: {describeDecodeError .badLayout}")
    else
    match cutAt bs j i (dashes bs i j) with
    | some (t :: rs) =>
      some (true, match decodeTagged (tagOf bs t) (fieldsOf bs rs) with
        | .ok p => .ok p
        | .error e => .error s!"{label}: {describeDecodeError e}")
    | _ => none

/-- **`decodeAscii` reads what `decodeShare` reads.** Whenever it gives an answer for the bytes
of a text, that answer is whether the text is in the hex form (`looksHex`), and the packed
record `decodeShare` returns, or the same error. -/
theorem decodeAscii_eq (label : String) (s : String) (r : Bool × Except String PackedRecord)
    (h : decodeAscii label s.toUTF8 = some r) :
    r = (looksHex (trimWs s), (decodeShare label s).map packRecord) := by
  unfold decodeAscii at h
  simp only [] at h
  generalize hi : skipWs s.toUTF8 s.toUTF8.size 0 = i at h
  generalize hj : skipWsEnd s.toUTF8 s.toUTF8.size s.toUTF8.size = j at h
  split at h
  case isTrue => exact absurd h (by simp)
  rename_i hA
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hA
  have hasc : ∀ b ∈ s.toUTF8.data.toList, b < 128 := by
    have := allBytes_seg (· < 128) s.toUTF8 (Nat.zero_le _) (Nat.le_refl s.toUTF8.size)
    rw [Nat.sub_zero, hA, segB_all] at this
    intro b hb
    simpa using List.all_eq_true.mp this.symm b hb
  split at h
  case isTrue hW =>
    have hW' := allBytes_seg isWsByte s.toUTF8 (Nat.zero_le _) (Nat.le_refl s.toUTF8.size)
    rw [Nat.sub_zero, hW, segB_all] at hW'
    have hall : s.toList.all Char.isWhitespace = true := by
      rw [ofList_seg s (List.all_eq_true.mpr (by simpa using hasc)), String.toList_ofList, seg,
        segB_all, List.all_map]
      apply List.all_eq_true.mpr
      intro b hb
      rw [Function.comp_apply, (asciiChar_spec b (hasc b hb)).2.2.1]
      exact List.all_eq_true.mp hW'.symm b hb
    have htrim : trimWs s = String.ofList [] := by
      rw [trimWs]
      rcases dropWhile_nil_or Char.isWhitespace s.toList with ⟨hd, _⟩ | ⟨a, _, _, ha⟩
      · rw [hd]; rfl
      · rw [hall] at ha; exact absurd ha (by decide)
    rw [← Option.some.inj h, readerSpec, htrim, decodeShare_of_trimWs label s [] htrim rfl]
    rfl
  split at h
  case isTrue => exact absurd h (by simp)
  rename_i hT
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨⟨⟨⟨hij, hjn⟩, hpre⟩, hpost⟩, hbi⟩, hbj⟩ := hT
  have hpre' : (segB s.toUTF8 0 i).all isWsByte = true := by
    rw [← allBytes_seg _ _ (Nat.zero_le i) (by omega), Nat.sub_zero]; exact hpre
  have hpost' : (segB s.toUTF8 j s.toUTF8.size).all isWsByte = true := by
    rw [← allBytes_seg _ _ hjn (Nat.le_refl _)]; exact hpost
  obtain ⟨htrim, htrim'⟩ := trimWs_seg s i j hasc hij hjn hpre' hpost' hbi hbj
  have hdec := decodeShare_of_trimWs label s _ htrim htrim'
  rw [htrim, hdec]
  clear htrim hdec hi hj hpre hpost hpre' hpost' hbi hbj hA
  generalize s.toUTF8 = bs at *
  have hex : ∀ x y, (bs.extract x y).data.toList.map asciiChar = seg bs x y := fun x y => by
    rw [data_extract_eq]; rfl
  simp only [hex] at h
  have hlen : (String.ofList (seg bs i j)).length = j - i := by
    rw [String.length_ofList, seg, List.length_map, length_segB bs hjn]
  have hlook := looksHex_ascii (segB bs i j) (fun b hb => hasc b (mem_segB hb))
  rw [← allBytes_seg _ bs (Nat.le_of_lt hij) hjn, ← allBytes_seg _ bs (Nat.le_of_lt hij) hjn]
    at hlook
  change looksHex (String.ofList (seg bs i j)) = _ at hlook
  generalize allBytes (fun x => x != 45) bs (j - i) i = p at h hlook
  generalize allBytes (fun b => !isWsByte b) bs (j - i) i = q at h hlook
  split at h
  case isTrue => exact (Option.some.inj h).symm
  rename_i hbig
  split at h
  case isTrue hnh =>
    have hl : looksHex (String.ofList (seg bs i j)) = false := by
      rw [hlook]; revert hnh; cases p <;> cases q <;> decide
    have hgt : (String.ofList (seg bs i j)).length > maxWordShareChars := by
      rw [hlen]; simp only [maxWordShareChars, smallText] at *; omega
    rw [← Option.some.inj h, hl]
    simp only [decodeShare, htrim', hl, hgt, Bool.false_eq_true, ↓reduceIte]
    rfl
  rename_i hh
  have hl : looksHex (String.ofList (seg bs i j)) = true := by
    rw [hlook]; revert hh; cases p <;> cases q <;> decide
  split at h
  case isTrue hgt =>
    rw [← Option.some.inj h, hl]
    simp only [decodeShare, htrim', hl, hlen, hgt, ↓reduceIte]
    rfl
  rename_i hle
  have hcount : countBytes (· == 45) bs (j - i) i 0 = (seg bs i j).count '-' := by
    rw [countBytes_seg _ bs (Nat.le_of_lt hij) hjn, seg,
      count_dash_ascii _ fun b hb => hasc b (mem_segB hb)]
  split at h
  case isTrue hd =>
    have hbad := decodeChars_badLayout (seg bs i j) (by rw [length_splitDash, ← hcount]; omega)
    rw [← Option.some.inj h, hl]
    simp only [decodeShare, htrim', hl, hlen, hle, ↓reduceIte, Encoding.decode,
      String.toList_ofList, hbad]
    rfl
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i t rs hcut
  obtain ⟨hsplit, hr⟩ := cutAt_eq bs j hasc hjn _ i _ hcut
  have hT := decodeTagged_eq (seg bs i j) (seg bs t.1 t.2) (rs.map fun r => seg bs r.1 r.2)
    (by rw [hsplit]; rfl)
  rw [List.map_map] at hT
  have hF := decodeTagged_fieldsOf bs (seg bs t.1 t.2) rs fun r hr' =>
    ⟨(hr r (List.mem_cons_of_mem _ hr')).1,
      Nat.le_trans (hr r (List.mem_cons_of_mem _ hr')).2 hjn⟩
  have hTag := decodeTagged_congr _ _ (fieldsOf bs rs)
    (fmtOfTag_tagOf bs t (Nat.le_trans (hr t (by simp)).2 hjn))
  rw [hTag, hF] at h
  change some (true, match decodeTagged (seg bs t.1 t.2)
      (rs.map ((fun l => hexB l) ∘ fun r => seg bs r.1 r.2)) with
    | .ok p => .ok p
    | .error e => .error s!"{label}: {describeDecodeError e}") = some r at h
  rw [hT] at h
  rw [← Option.some.inj h, hl]
  simp only [decodeShare, htrim', hl, hlen, hle, ↓reduceIte, Encoding.decode,
    String.toList_ofList]
  cases decodeChars (seg bs i j) <;> rfl

end QedShare.Cli
