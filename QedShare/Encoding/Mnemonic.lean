import QedShare.Encoding.Format
import QedShare.Encoding.Wordlist
import QedShare.Encoding.Bits

/-!
# Word shares

The word form of a share: the same record as the `qs1`/`qs2`/`qs3` hex form, written as BIP-39 English words
so it is easier to write on paper and read aloud ([README: Share format](https://github.com/KhaledSaeed18/qedshare#share-format)).

```
bytes = version(1) ‖ setid(4) ‖ k(1) ‖ x(1) ‖ len(1) ‖ payload(len) ‖ token ‖ crc32(4)
words = the bytes in 11-bit groups (`Bits.pack`), each group as a word, separated by spaces
```

`version` is 1 for the `qs1` record (CRC-32 secret tag), 2 for `qs2` (AMD tag) and 3 for `qs3`
(AMD tag and share token). `token` is the 16-byte share token in version 3 and absent before.
`crc32` is the CRC-32 of all bytes before it (accident detection only, as in the hex form). The
one-byte `len` limits word shares to payloads of at most 255 bytes, i.e. secrets of at most
251 bytes in version 1 (4-byte tag), 223 bytes in version 2 (32-byte tag) and `223 − 16k` bytes
in version 3 (the token polynomial adds `16k`).

Decoding accepts any whitespace between words, upper case and 4-letter abbreviations
(`Wordlist.lookup`), and checks, in order: every word is known, the version, the payload length,
that the words are exactly the canonical encoding of the bytes they decode to (right word count,
zero padding bits), and the checksum.

**Not BIP-39.** These words are not a BIP-39 mnemonic and must never be used as a wallet seed.

`decode_encode` proves that decoding an encoded share gives back exactly the same record.
-/

namespace QedShare
namespace Mnemonic

open Encoding Shamir

/-- Version byte of the word format: 1 for `qs1` records, 2 for `qs2`, 3 for `qs3`. -/
def version : Fmt → UInt8
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

/-- Read the version byte. -/
def fmtOfVersion (v : UInt8) : Option Fmt :=
  if v = 1 then some .v1 else if v = 2 then some .v2 else if v = 3 then some .v3 else none

/-- Reading a written version byte gives its format. -/
theorem fmtOfVersion_version (f : Fmt) : fmtOfVersion (version f) = some f := by
  cases f <;> decide

/-- Everything the checksum covers: `version ‖ setid ‖ k ‖ x ‖ len ‖ payload ‖ token`. -/
def body (r : ShareRecord) : List UInt8 :=
  version r.fmt :: (Crc32.toBytes r.setId ++
    r.k :: r.share.x.val :: r.share.ys.length.toUInt8 :: (r.share.ys.map (·.val) ++
      r.token.map (·.val)))

/-- All bytes of the word form: the body followed by its CRC-32. -/
def bytes (r : ShareRecord) : List UInt8 := body r ++ Crc32.toBytes (Crc32.crc32 (body r))

/-- The word for an 11-bit number (`""` outside `0 … 2047`, which `pack` never produces). -/
def wordOf (n : Nat) : String := (Wordlist.words[n]?).getD ""

/-- The words of a record. -/
def encodeWords (r : ShareRecord) : List String := (Bits.pack (bytes r)).map wordOf

/-- The words of a record as characters, separated by single spaces. -/
def encodeChars (r : ShareRecord) : List Char :=
  [' '].intercalate ((encodeWords r).map String.toList)

/-- Encode a record as a word share (lowercase words separated by spaces). -/
def encode (r : ShareRecord) : String := String.ofList (encodeChars r)

/-! ## Splitting text into words -/

/-- Split characters at every character satisfying `p` (empty pieces are kept). -/
def splitBy (p : Char → Bool) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if p c then [] :: splitBy p cs
    else match splitBy p cs with
      | [] => [[c]]
      | f :: fs => (c :: f) :: fs

/-- The words of a text: pieces between whitespace, empty pieces dropped. -/
def splitWords (cs : List Char) : List (List Char) :=
  (splitBy Char.isWhitespace cs).filter (!·.isEmpty)

/-- Text with no separator is a single piece. -/
theorem splitBy_of_forall {p : Char → Bool} (f : List Char) (h : ∀ c ∈ f, p c = false) :
    splitBy p f = [f] := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [splitBy, h.1, ih h.2]

/-- A piece without separators, then a separator, then the rest: the piece comes first. -/
theorem splitBy_append {p : Char → Bool} (f rest : List Char) (h : ∀ c ∈ f, p c = false)
    (c : Char) (hc : p c = true) : splitBy p (f ++ c :: rest) = f :: splitBy p rest := by
  induction f with
  | nil => simp [splitBy, hc]
  | cons d f ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [splitBy, h.1, ih h.2]

/-- Joining non-empty, whitespace-free words with spaces and splitting again gives the words. -/
theorem splitWords_intercalate (ws : List (List Char))
    (h : ∀ w ∈ ws, w ≠ [] ∧ ∀ c ∈ w, c.isWhitespace = false) :
    splitWords ([' '].intercalate ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (by simp)
    have hrest : ∀ v ∈ ws, v ≠ [] ∧ ∀ c ∈ v, c.isWhitespace = false :=
      fun v hv => h v (by simp [hv])
    cases ws with
    | nil =>
      simp only [List.intercalate_singleton, splitWords, splitBy_of_forall w hw.2]
      simp [hw.1]
    | cons v vs =>
      have := ih hrest
      simp only [splitWords] at this ⊢
      rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append,
        splitBy_append w _ hw.2 ' ' (by decide), List.filter_cons, this]
      simp [hw.1]

/-! ## Decoding -/

/-- Why a word share could not be decoded. Errors name positions, never the words themselves. -/
inductive DecodeError where
  /-- The word at this position (counting from 0) is not in the word list. -/
  | unknownWord (pos : Nat)
  /-- Too few or too many words, or the length field does not fit. -/
  | badLength
  /-- The version number is not 1, 2 or 3. -/
  | badVersion
  /-- The words are not exactly what encoding the decoded bytes gives (e.g. wrong padding). -/
  | notCanonical
  /-- The checksum does not match: the share was mistyped or damaged. -/
  | badChecksum
  deriving DecidableEq, Repr

/-- Look up every word; `pos` is the position of the first one. -/
def lookupAll : List (List Char) → Nat → Except DecodeError (List Nat)
  | [], _ => .ok []
  | w :: ws, pos =>
    match Wordlist.lookup (String.ofList w) with
    | some n => (n :: ·) <$> lookupAll ws (pos + 1)
    | none => .error (.unknownWord pos)

/-- The set id from its 4 bytes. -/
def setIdOf (s0 s1 s2 s3 : UInt8) : UInt32 := (fromBytes4 [s0, s1, s2, s3]).getD 0

/-- Decode word numbers into a record (see the module comment for the checks). -/
def decodeNums (ns : List Nat) : Except DecodeError ShareRecord :=
  match Bits.unpack (11 * ns.length / 8) ns with
  | v :: s0 :: s1 :: s2 :: s3 :: k :: x :: len :: rest =>
    match fmtOfVersion v with
    | none => .error .badVersion
    | some f =>
      let payload := rest.take len.toNat
      let token := (rest.drop len.toNat).take (tokenLen f)
      let crcBytes := (rest.drop (len.toNat + tokenLen f)).take 4
      if payload.length ≠ len.toNat ∨ token.length ≠ tokenLen f ∨ crcBytes.length ≠ 4 then
        .error .badLength
      else
        let r : ShareRecord :=
          ⟨setIdOf s0 s1 s2 s3, k, ⟨⟨x⟩, payload.map GF256.mk⟩, f, token.map GF256.mk⟩
        if Bits.pack (body r ++ crcBytes) ≠ ns then .error .notCanonical
        else if crcBytes ≠ Crc32.toBytes (Crc32.crc32 (body r)) then .error .badChecksum
        else .ok r
  | _ => .error .badLength

/-- Decode a word share given as characters. -/
def decodeChars (cs : List Char) : Except DecodeError ShareRecord := do
  decodeNums (← lookupAll (splitWords cs) 0)

/-- Decode a word share. -/
def decode (s : String) : Except DecodeError ShareRecord := decodeChars s.toList

/-! ## Round trip -/

/-- Below 2048, `wordOf n` is word number `n` of the list. -/
theorem wordOf_eq {n : Nat} (hn : n < 2048) : wordOf n = Wordlist.words[n]'(by
    rw [Wordlist.size_words]; exact hn) := by
  have hs : n < Wordlist.words.size := by rw [Wordlist.size_words]; exact hn
  simp [wordOf, hs]

/-- Looking up the words of numbers below 2048 gives back the numbers. -/
theorem lookupAll_map (ns : List Nat) (hns : ∀ n ∈ ns, n < 2048) (pos : Nat) :
    lookupAll (ns.map fun n => (wordOf n).toList) pos = .ok ns := by
  induction ns generalizing pos with
  | nil => rfl
  | cons n ns ih =>
    have hn : n < Wordlist.words.size := by
      rw [Wordlist.size_words]; exact hns n (by simp)
    have hrest : ∀ m ∈ ns, m < 2048 := fun m hm => hns m (by simp [hm])
    simp only [List.map_cons, lookupAll, String.ofList_toList,
      wordOf_eq (hns n (by simp)), Wordlist.lookup_getElem n hn, ih hrest]
    rfl

/-- Reading back the 4 bytes of a set id gives the set id. -/
theorem setIdOf_toBytes (w : UInt32) :
    setIdOf (w >>> 24).toUInt8 (w >>> 16).toUInt8 (w >>> 8).toUInt8 w.toUInt8 = w := by
  have h := fromBytes4_toBytes w
  simp only [Crc32.toBytes] at h
  simp [setIdOf, h]

/-- Taking the bytes of field elements and wrapping them again gives the same elements. -/
theorem map_mk_val (l : List GF256) : (l.map (·.val)).map GF256.mk = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

/-- Decoding the word numbers of a record with a payload of at most 255 bytes (and a token of the
length its format needs) gives the record. -/
theorem decodeNums_pack (r : ShareRecord) (hlen : r.share.ys.length ≤ 255)
    (htok : r.token.length = tokenLen r.fmt) :
    decodeNums (Bits.pack (bytes r)) = .ok r := by
  have hm : (bytes r).length ≤ 11 * (Bits.pack (bytes r)).length / 8 := by
    rw [Bits.length_pack]; omega
  obtain ⟨extra, hextra⟩ := Bits.unpack_pack_append _ _ hm
  have hl : (r.share.ys.length.toUInt8).toNat = r.share.ys.length := by
    simp [Nat.toUInt8]; omega
  unfold decodeNums
  rw [hextra, bytes]
  have hCl : (Crc32.toBytes (Crc32.crc32 (body r))).length = 4 := rfl
  generalize hC : Crc32.toBytes (Crc32.crc32 (body r)) = C at hCl
  have hbody : body r = version r.fmt :: (r.setId >>> 24).toUInt8 :: (r.setId >>> 16).toUInt8 ::
      (r.setId >>> 8).toUInt8 :: r.setId.toUInt8 :: r.k :: r.share.x.val ::
      r.share.ys.length.toUInt8 :: (r.share.ys.map (·.val) ++ r.token.map (·.val)) := rfl
  rw [hbody]
  simp only [List.cons_append, List.append_assoc]
  have hTl : (r.token.map (·.val)).length = tokenLen r.fmt := by simp [htok]
  have hP : List.take r.share.ys.length (List.map (fun x => x.val) r.share.ys ++
      (List.map (fun x => x.val) r.token ++ (C ++ extra))) =
      List.map (fun x => x.val) r.share.ys := List.take_left' (by simp)
  have hT : List.take (tokenLen r.fmt) (List.drop r.share.ys.length
      (List.map (fun x => x.val) r.share.ys ++ (List.map (fun x => x.val) r.token ++ (C ++ extra))))
      = List.map (fun x => x.val) r.token := by
    rw [List.drop_left' (by simp), List.take_left' hTl]
  have hD : List.take 4 (List.drop (r.share.ys.length + tokenLen r.fmt)
      (List.map (fun x => x.val) r.share.ys ++ (List.map (fun x => x.val) r.token ++ (C ++ extra))))
      = C := by
    rw [← List.drop_drop, List.drop_left' (by simp), List.drop_left' hTl, List.take_left' hCl]
  have hr : (⟨r.setId, r.k, ⟨⟨r.share.x.val⟩, r.share.ys⟩, r.fmt, r.token⟩ : ShareRecord) = r := rfl
  rw [hl, hP]
  simp only [fmtOfVersion_version]
  rw [hT, hD]
  simp only [setIdOf_toBytes, map_mk_val, hr, hC, List.length_map, hCl, htok]
  rw [hbody]
  simp

/-- Decoding the characters of an encoded record gives back the record. -/
theorem decodeChars_encodeChars (r : ShareRecord) (hlen : r.share.ys.length ≤ 255)
    (htok : r.token.length = tokenLen r.fmt) :
    decodeChars (encodeChars r) = .ok r := by
  have hns := Bits.pack_lt (bytes r)
  have hws : ∀ w ∈ (encodeWords r).map String.toList,
      w ≠ [] ∧ ∀ c ∈ w, c.isWhitespace = false := by
    intro w hw
    simp only [encodeWords, List.map_map, List.mem_map, Function.comp_apply] at hw
    obtain ⟨n, hn, rfl⟩ := hw
    rw [wordOf_eq (hns n hn)]
    exact Wordlist.words_wellFormed n _
  rw [decodeChars, encodeChars, splitWords_intercalate _ hws, encodeWords, List.map_map]
  have hcomp : (String.toList ∘ wordOf) = fun n => (wordOf n).toList := rfl
  rw [hcomp, lookupAll_map _ hns]
  exact decodeNums_pack r hlen htok

/-- **Round trip.** Decoding the word form of a share gives back exactly the same record, for every
record whose payload is at most 255 bytes and whose token has the length its format needs. -/
theorem decode_encode (r : ShareRecord) (hlen : r.share.ys.length ≤ 255)
    (htok : r.token.length = tokenLen r.fmt) :
    decode (encode r) = .ok r := by
  rw [decode, encode, String.toList_ofList, decodeChars_encodeChars r hlen htok]

end Mnemonic
end QedShare
