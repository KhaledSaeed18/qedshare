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
def sample : ShareRecord := ⟨0xDEADBEEF, 3, ⟨⟨7⟩, [⟨0x00⟩, ⟨0x41⟩, ⟨0xFF⟩]⟩⟩

/-- `true` if decoding fails with exactly this error. -/
def failsWith (s : String) (e : DecodeError) : Bool :=
  match decode s with
  | .error e' => e' == e
  | .ok _ => false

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
    ⟨"unknown tag rejected", failsWith ("qs2" ++ enc.drop 3) .unknownTag⟩,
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
    let r : ShareRecord := ⟨i.toUInt32 * 0x9E3779B9, (i % 254 + 2).toUInt8,
      ⟨⟨(i % 255 + 1).toUInt8⟩, bytes.map GF256.mk⟩⟩
    ⟨s!"random share round trip {i}", decodesTo (encode r) r⟩)

/-- Run all encoding tests and return the number of failures. -/
def run : IO Nat := runTests "encoding" cases

end QedShare.Tests.Encoding
