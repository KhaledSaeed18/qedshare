import QedShareCli.FastDecode

/-!
# Reading any ASCII share text from its bytes

`decodePackedForm` (in `FastDecode`) reads well-formed hex shares from their bytes and hands
everything else to the list-based `decodeShare`: a share that is cut short, has a character that
is not a hex digit, or is written in upper case. For a share of a 1 MiB secret that costs about
100 MB.

`decodeAscii` reads any text made of ASCII bytes without a list as long as the text. It follows
`decodeShare`: trim, decide between hex and words, check the length, cut at `-`, decode the
fields. Only the one long field (the payload, in a share) is handled as bytes; the short fields
around it go through the list functions of the specification themselves. `decodeAscii_eq`
proves that it returns exactly what `decodeShare` returns.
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

/-! ## Cutting at `-` -/

/-- Cutting text with a `-` in it: the fields before that `-`, then the fields after it. -/
theorem splitDash_append_dash (X Y : List Char) :
    splitDash (X ++ '-' :: Y) = splitDash X ++ splitDash Y := by
  induction X with
  | nil => simp [splitDash]
  | cons c X ih =>
    by_cases h : c = '-'
    · subst h; simp [splitDash, ih]
    · rw [List.cons_append, splitDash_cons_of_ne _ _ h, splitDash_cons_of_ne _ _ h, ih]
      have hne := splitDash_ne_nil X
      cases hX : splitDash X with
      | nil => exact absurd hX hne
      | cons f fs => rfl

/-- The fields of text made of a head, a `-`, a long field without `-`, and a tail that is empty
or starts with `-`. -/
theorem splitDash_parts (H P T : List Char) (hP : '-' ∉ P) :
    splitDash (H ++ '-' :: P) = splitDash H ++ [P] ∧
      splitDash (H ++ '-' :: (P ++ '-' :: T)) = splitDash H ++ P :: splitDash T := by
  constructor
  · rw [splitDash_append_dash, splitDash_of_not_mem P hP]
  · rw [splitDash_append_dash, splitDash_append P T hP]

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

/-- The fields of ASCII text `i … j` with a long field `a … b` that has no `-`, a `-` just before
it, and the end of the text or a `-` just after it. -/
theorem splitDash_seg (bs : ByteArray) (i a b j : Nat)
    (hasc : ∀ c ∈ bs.data.toList, c < 128) (hia : i < a) (hab : a ≤ b) (hbj : b ≤ j)
    (hjn : j ≤ bs.size) (hda : bs.get! (a - 1) = 45) (hdb : b = j ∨ bs.get! b = 45)
    (hP : (segB bs a b).all (· != 45) = true) :
    splitDash (seg bs i j) = splitDash (seg bs i (a - 1)) ++ seg bs a b ::
      (if b = j then [] else splitDash (seg bs (b + 1) j)) := by
  have hdash : ∀ x, x < bs.size → bs.get! x = 45 → seg bs x (x + 1) = ['-'] := by
    intro x hx h45
    rw [seg, segB_one bs hx, h45]; rfl
  have hPd : '-' ∉ seg bs a b := by
    intro hc
    obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hc
    have h45 := ((asciiChar_spec c (hasc c (mem_segB hcm))).2.2.2).mp hce
    have := List.all_eq_true.mp hP c hcm
    simp [h45] at this
  have h1 : seg bs i j = seg bs i (a - 1) ++ '-' :: (seg bs a b ++ seg bs b j) := by
    rw [seg_append bs (show i ≤ a - 1 by omega) (show a - 1 ≤ j by omega),
      seg_append bs (Nat.sub_le a 1) (show a ≤ j by omega), seg_append bs hab hbj]
    have := hdash (a - 1) (by omega) hda
    rw [show a - 1 + 1 = a by omega] at this
    rw [this]; rfl
  rw [h1]
  by_cases hb : b = j
  · subst hb
    have hnil : seg bs b b = [] := by simp [seg, segB]
    rw [hnil, List.append_nil, (splitDash_parts _ _ [] hPd).1]
    simp
  · have hb45 : bs.get! b = 45 := hdb.resolve_left hb
    have h2 : seg bs b j = '-' :: seg bs (b + 1) j := by
      rw [seg_append bs (Nat.le_succ b) (show b + 1 ≤ j by omega), hdash b (by omega) hb45]; rfl
    rw [h2, (splitDash_parts _ _ _ hPd).2]
    simp [hb]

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
nothing worth saving. Also the most the fields around the long field may take together. -/
def smallText : Nat := 16384

/-- Loop for `longRun`: `p` is the byte looked at, `cur` where the current run started, and
`a … b` the longest run so far. -/
def longRunLoop (bs : ByteArray) (j : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, a, b => (a, b)
  | n + 1, p, cur, a, b =>
    if p ≥ j then (if p - cur > b - a then (cur, p) else (a, b))
    else if bs.get! p == 45 then
      if p - cur > b - a then longRunLoop bs j n (p + 1) (p + 1) cur p
      else longRunLoop bs j n (p + 1) (p + 1) a b
    else longRunLoop bs j n (p + 1) cur a b

/-- The longest run of bytes without `-` between `i` and `j`. Nothing is proven about it:
`decodeAscii` checks what it needs. -/
def longRun (bs : ByteArray) (i j : Nat) : Nat × Nat := longRunLoop bs j (j - i + 1) i i i i

/-- Read one share from ASCII bytes without a list as long as the text; `none` if the bytes are
not all ASCII, or the text is not one long field with short fields around it (then the caller
uses `decodeShare`). What it returns is what `looksHex` and `decodeShare` return
(`decodeAscii_eq`).

It follows `decodeShare`: trim (the ends found by `skipWs` and `skipWsEnd` are checked), decide
between hex and words, check the length, cut at `-` (around the longest field, which is checked
to have no `-`), and decode the fields: the long one from the bytes, the others as lists. -/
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
    let ab := longRun bs i j
    let a := ab.1
    let b := ab.2
    if !(decide (i < a) && decide (a ≤ b) && decide (b ≤ j) && bs.get! (a - 1) == 45 &&
        (decide (b = j) || bs.get! b == 45) && allBytes (· != 45) bs (b - a) a &&
        decide ((a - i) + (j - b) ≤ smallText))
    then none else
    let F := splitDash ((bs.extract i (a - 1)).data.toList.map asciiChar)
    let G := if b = j then [] else splitDash ((bs.extract (b + 1) j).data.toList.map asciiChar)
    let pl := if (b - a) % 2 = 1 then none
      else unhexAll bs ((b - a) / 2) a (ByteArray.emptyWithCapacity ((b - a) / 2))
    match F with
    | [] => none
    | t :: F' =>
      some (true, match decodeTagged t (F'.map hexB ++ pl :: G.map hexB) with
        | .ok p => .ok p
        | .error e => .error s!"{label}: {describeDecodeError e}")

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
  split at h
  case isTrue => exact absurd h (by simp)
  rename_i hR
  generalize longRun bs i j = ab at h hR
  obtain ⟨a, b⟩ := ab
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨hia, hab⟩, hbj⟩, hda⟩, hdb⟩, hP⟩, _⟩ := hR
  have hP' : (segB bs a b).all (· != 45) = true := by
    rw [← allBytes_seg _ bs hab (by omega)]; exact hP
  have hsplit := splitDash_seg bs i a b j hasc hia hab hbj hjn hda hdb hP'
  simp only [unhex_seg bs a b hab (by omega)] at h
  split at h
  case h_1 => exact absurd h (by simp)
  rename_i t F' hF
  rw [hF] at hsplit
  have hT := decodeTagged_eq (seg bs i j) t
    (F' ++ seg bs a b :: (if b = j then [] else splitDash (seg bs (b + 1) j)))
    (by rw [hsplit]; rfl)
  simp only [List.map_append, List.map_cons] at hT
  rw [hT] at h
  rw [← Option.some.inj h, hl]
  simp only [decodeShare, htrim', hl, hlen, hle, ↓reduceIte, Encoding.decode,
    String.toList_ofList]
  cases decodeChars (seg bs i j) <;> rfl


/-- The reader for text that is not a well-formed hex share: `decodeAscii` if it applies,
`decodeShare` on lists otherwise (text with a byte that is not ASCII, or with more than one
long field). -/
def decodeOther (label : String) (s : String) : Bool × Except String PackedRecord :=
  match decodeAscii label s.toUTF8 with
  | some r => r
  | none => readerSpec label s

/-- `decodeOther` reads what `decodeShare` reads, packed. -/
theorem decodeOther_eq (label s : String) : decodeOther label s = readerSpec label s := by
  unfold decodeOther
  split
  · rename_i r h; exact decodeAscii_eq label s r h
  · rfl

/-- Read one share, hex or words, into a packed record, and say whether it is in the hex form.
A well-formed hex share and any other ASCII text are read from their bytes; only text with
other characters, or with more than one long field, is read by `decodeShare` on lists. Returns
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
text is never copied into a `String` (`decodeBytes_eq`). Only the fallback to `decodeShare`
builds the string. -/
def decodeBytes (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    Bool × Except String PackedRecord :=
  decodeFormB (fun _ =>
    match decodeAscii label bs with
    | some r => r
    | none => readerSpec label (String.ofByteArray bs h)) label bs

/-- **`decodeBytes` is `decodePackedForm` on the text with those bytes**, so it returns what
`looksHex` and `decodeShare` return for that text. -/
theorem decodeBytes_eq (label : String) (bs : ByteArray) (h : bs.IsValidUTF8) :
    decodeBytes label bs h = readerSpec label (String.ofByteArray bs h) := by
  rw [readerSpec, ← decodePackedForm_eq]
  rfl

end QedShare.Cli
