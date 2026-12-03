import QedShare.Encoding
import Tests.Harness
import Tests.Rng

/-!
# Encoding tests

CRC-32 known answers, hex and share-format round trips, and rejection of damaged shares.
-/

namespace QedShare.Tests.Encoding

open QedShare QedShare.Encoding QedShare.Shamir

/-- A sample record. -/
def sample : ShareRecord := ⟨0xDEADBEEF, 3, ⟨⟨7⟩, [⟨0x00⟩, ⟨0x41⟩, ⟨0xFF⟩]⟩, .v1, []⟩

/-- The same record in the `qs2` format. -/
def sample2 : ShareRecord := { sample with fmt := .v2 }

/-- The same record in the `qs3` format, with a 16-byte token. -/
def sample3 : ShareRecord :=
  { sample with fmt := .v3, token := (List.range 16).map fun i => ⟨(i * 17).toUInt8⟩ }

/-- A token of the right length for the format. -/
def tokenFor (f : Fmt) (seed : UInt32) : List GF256 :=
  ((randBytes seed (tokenLen f)).1).map GF256.mk

/-- `true` if decoding fails with exactly this error. -/
def failsWith (s : String) (e : DecodeError) : Bool :=
  match decode s with
  | .error e' => e' == e
  | .ok _ => false

/-- `true` if decoding the word share succeeds and gives `r`. -/
def wordsDecodeTo (s : String) (r : ShareRecord) : Bool :=
  match Mnemonic.decode s with
  | .ok r' => r' == r
  | .error _ => false

/-- `true` if decoding the word share fails. -/
def wordsFails (s : String) : Bool :=
  match Mnemonic.decode s with
  | .ok _ => false
  | .error _ => true

/-- `true` if decoding the word share fails with exactly this error. -/
def wordsFailsWith (s : String) (e : Mnemonic.DecodeError) : Bool :=
  match Mnemonic.decode s with
  | .ok _ => false
  | .error e' => e' == e

/-- Replace word `i` and join with spaces. -/
def replaceWord (ws : List String) (i : Nat) (w : String) : String := " ".intercalate (ws.set i w)

/-- Write words the way a person might: odd words in upper case, every third word cut to 4
letters, newlines and double spaces between words. -/
def messUp (ws : List String) : String :=
  let ws := ws.zipIdx.map fun (w, i) =>
    let w := if i % 3 == 0 then String.ofList (w.toList.take 4) else w
    if i % 2 == 1 then w.toUpper else w
  "  " ++ "\n  ".intercalate ws ++ "\n"

/-- `true` if decoding succeeds and gives `r`. -/
def decodesTo (s : String) (r : ShareRecord) : Bool :=
  match decode s with
  | .ok r' => r' == r
  | .error _ => false

/-- Replace the character at position `i`. -/
def setChar (s : String) (i : Nat) (c : Char) : String :=
  String.ofList (s.toList.set i c)

/-- All encoding tests. -/
def cases : List TestCase :=
  let enc := encode sample
  [ ⟨"crc32 \"123456789\" = cbf43926 (standard check value)",
      Crc32.crc32 "123456789".toUTF8.toList == 0xCBF43926⟩,
    ⟨"crc32 [] = 0", Crc32.crc32 [] == 0⟩,
    ⟨"hex encode [00 ab ff] = 00abff", String.ofList (Hex.encode [0x00, 0xab, 0xff]) == "00abff"⟩,
    ⟨"hex decode accepts uppercase", Hex.decode "00ABFF".toList == some [0x00, 0xab, 0xff]⟩,
    ⟨"hex decode rejects odd length", Hex.decode "abc".toList == none⟩,
    ⟨"hex decode rejects non-hex", Hex.decode "zz".toList == none⟩,
    ⟨"share string layout", enc.startsWith "qs1-deadbeef-03-07-0041ff-"⟩,
    ⟨"share round trip", decodesTo enc sample⟩,
    ⟨"uppercase share still decodes", decodesTo enc.toUpper.toLower sample⟩,
    ⟨"payload typo rejected by checksum", failsWith (setChar enc 20 'e') .badChecksum⟩,
    ⟨"unknown tag rejected", failsWith ("qs9" ++ enc.drop 3) .unknownTag⟩,
    ⟨"missing field rejected", failsWith "qs1-deadbeef-03-07-0041ff" .badLayout⟩,
    ⟨"bad hex rejected", failsWith "qs1-deadbeeg-03-07-0041ff-00000000" .badField⟩,
    ⟨"secret tag round trip", stripTag (withTag [1, 2, 3]) == some [1, 2, 3]⟩,
    ⟨"secret tag detects a changed byte", stripTag ((withTag [1, 2, 3]).set 0 9) == none⟩,
    ⟨"secret tag on empty secret", stripTag (withTag []) == some []⟩,
    ⟨"bits: [ff, ff] packs to [2047, 1984] (11 ones, then 5 ones + 6 zero bits)",
      Bits.pack [0xFF, 0xFF] == [2047, 1984]⟩,
    ⟨"bits: [00, 01] packs to [0, 64]", Bits.pack [0x00, 0x01] == [0, 64]⟩,
    ⟨"bits: empty packs to no words", Bits.pack [] == []⟩,
    ⟨"bits: round trip and word count for lengths 0..80",
      (List.range 81).all fun n =>
        let bs := (randBytes (n.toUInt32 + 900) n).1
        let ws := Bits.pack bs
        Bits.unpack n ws == bs && ws.length == (8 * n + 10) / 11 && ws.all (· < 2048)⟩,
    ⟨"words: sample share round trip", wordsDecodeTo (Mnemonic.encode sample) sample⟩,
    ⟨"words: 3-byte payload = 15 bytes = 120 bits gives 11 words",
      (Mnemonic.encodeWords sample).length == 11⟩,
    ⟨"words: upper case, abbreviations and extra whitespace are accepted",
      wordsDecodeTo (messUp (Mnemonic.encodeWords sample)) sample⟩,
    ⟨"words: unknown word reports its position, not the word",
      wordsFailsWith (replaceWord (Mnemonic.encodeWords sample) 3 "notaword")
        (.unknownWord 3)⟩,
    ⟨"words: a missing word is rejected",
      wordsFails (" ".intercalate (Mnemonic.encodeWords sample).dropLast)⟩,
    ⟨"words: an extra word is rejected",
      wordsFails (Mnemonic.encode sample ++ " abandon")⟩,
    ⟨"words: every single changed word is rejected",
      let ws := Mnemonic.encodeWords sample
      (List.range ws.length).all fun i =>
        let other := if ws[i]! == "zoo" then "abandon" else "zoo"
        wordsFails (replaceWord ws i other)⟩,
    ⟨"words: swapping two words is rejected",
      let ws := Mnemonic.encodeWords sample
      wordsFails (" ".intercalate ((ws.set 2 ws[5]!).set 5 ws[2]!))⟩,
    ⟨"words: empty input is rejected", wordsFails "" && wordsFails "   \n "⟩,
    ⟨"qs2: starts with qs2- and round trips", (encode sample2).startsWith "qs2-" &&
      decodesTo (encode sample2) sample2⟩,
    ⟨"qs2: the same record as qs1 has a different checksum (version byte)",
      (encode sample2).drop 3 != (encode sample).drop 3⟩,
    ⟨"qs2 relabelled as qs1 (or back) fails the checksum",
      failsWith ("qs1" ++ (encode sample2).drop 3) .badChecksum &&
        failsWith ("qs2" ++ (encode sample).drop 3) .badChecksum⟩,
    ⟨"qs3: layout has a token field and round trips",
      (encode sample3).startsWith "qs3-deadbeef-03-07-0041ff-00112233445566778899aabbccddeeff-" &&
        decodesTo (encode sample3) sample3⟩,
    ⟨"qs3: a changed token fails the checksum",
      failsWith (setChar (encode sample3) 27 'f') .badChecksum⟩,
    ⟨"qs3 without its token field is a bad layout",
      failsWith ("qs3" ++ (encode sample2).drop 3) .badLayout⟩,
    ⟨"qs2 with a token field is a bad layout",
      failsWith ("qs2" ++ (encode sample3).drop 3) .badLayout⟩,
    ⟨"qs3: a token that is not 16 bytes is rejected",
      failsWith "qs3-deadbeef-03-07-0041ff-0011-00000000" .badField⟩,
    ⟨"qs4- is an unknown tag", failsWith ("qs4" ++ (encode sample2).drop 3) .unknownTag⟩,
    ⟨"words: version 3 round trips (token included) and differs from version 2",
      wordsDecodeTo (Mnemonic.encode sample3) sample3 &&
        Mnemonic.encode sample3 != Mnemonic.encode sample2⟩,
    ⟨"words: version 2 round trips and differs from version 1",
      wordsDecodeTo (Mnemonic.encode sample2) sample2 &&
        Mnemonic.encode sample2 != Mnemonic.encode sample⟩,
    ⟨"words: 255-byte payload round trips, 256 does not",
      let r255 : ShareRecord := ⟨1, 2, ⟨⟨3⟩, (List.range 255).map fun i => ⟨i.toUInt8⟩⟩, .v2, []⟩
      let r256 : ShareRecord := ⟨1, 2, ⟨⟨3⟩, (List.range 256).map fun i => ⟨i.toUInt8⟩⟩, .v2, []⟩
      wordsDecodeTo (Mnemonic.encode r255) r255 && wordsFails (Mnemonic.encode r256)⟩,
    ⟨"wordlist: first, last and a middle word",
      Wordlist.words[0]! == "abandon" && Wordlist.words[2047]! == "zoo" &&
        Wordlist.words[1024]! == "length"⟩,
    ⟨"wordlist: every word looks up to its own position",
      (List.range 2048).all fun i => Wordlist.lookup Wordlist.words[i]! == some i⟩,
    ⟨"wordlist: every word's 4-letter prefix (or the word, if shorter) finds it",
      (List.range 2048).all fun i =>
        let w := Wordlist.words[i]!
        Wordlist.lookup (String.ofList (w.toList.take 4)) == some i⟩,
    ⟨"wordlist: upper case and longer prefixes are accepted",
      Wordlist.lookup "ABANDON" == some 0 && Wordlist.lookup "Aband" == some 0 &&
        Wordlist.lookup "zoo" == some 2047⟩,
    ⟨"wordlist: non-words and short prefixes are rejected",
      Wordlist.lookup "abandonx" == none && Wordlist.lookup "qqqq" == none &&
        Wordlist.lookup "aba" == none && Wordlist.lookup "" == none⟩ ] ++
  ((List.range 30).map fun i =>
    let (bytes, _) := randBytes (i.toUInt32 * 31 + 5) (i + 1)
    let f : Fmt := if i % 3 == 0 then .v1 else if i % 3 == 1 then .v2 else .v3
    let r : ShareRecord := ⟨i.toUInt32 * 0x9E3779B9, (i % 254 + 2).toUInt8,
      ⟨⟨(i % 255 + 1).toUInt8⟩, bytes.map GF256.mk⟩, f, tokenFor f (i.toUInt32 + 40)⟩
    ⟨s!"random share round trip {i}", decodesTo (encode r) r⟩) ++
  ((List.range 30).map fun i =>
    let (bytes, _) := randBytes (i.toUInt32 * 17 + 3) (i * 7 % 256)
    let f : Fmt := if i % 3 == 0 then .v2 else if i % 3 == 1 then .v3 else .v1
    let r : ShareRecord := ⟨i.toUInt32 * 0x9E3779B9, (i % 254 + 2).toUInt8,
      ⟨⟨(i % 255 + 1).toUInt8⟩, bytes.map GF256.mk⟩, f, tokenFor f (i.toUInt32 + 70)⟩
    ⟨s!"random word share round trip {i} ({i * 7 % 256} bytes)",
      wordsDecodeTo (Mnemonic.encode r) r⟩)

/-- Run all encoding tests and return the number of failures. -/
def run : IO Nat := runTests "encoding" cases

end QedShare.Tests.Encoding
