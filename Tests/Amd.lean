import QedShare.Encoding
import Tests.Harness
import Tests.Rng
import Tests.Tower

/-!
# AMD tag tests

Known answers from an independent Python model, round trips over many lengths, the choice of `D`,
and changes a forger could make (one byte, an offset, scaling every byte) that must be refused.
-/

namespace QedShare.Tests.Amd

open QedShare Amd

/-- Bytes as field elements. -/
def gs (bs : List UInt8) : List GF256 := bs.map GF256.mk

/-- The test key `00112233…ff`. -/
def key : GF2_128 := Tower.h128 "00112233445566778899aabbccddeeff"

/-- Tag of `s` under `key`, as hex. -/
def tagHex (s : String) : String := Tower.hex (tag (gs s.toUTF8.toList) key)

/-- Pseudo-random secret of length `n`, and a pseudo-random key. -/
def sample (seed : UInt32) (n : Nat) : List GF256 × GF2_128 :=
  let (bs, seed') := randBytes seed n
  let (ks, _) := randBytes seed' 16
  (gs bs, ByteCoords.ofBytes (gs ks))

/-- Multiply every byte by `a`. -/
def scaleAll (a : GF256) (e : List GF256) : List GF256 := e.map (a * ·)

/-- Change byte `i` by XOR with `d`. -/
def flip (i : Nat) (d : UInt8) (e : List GF256) : List GF256 :=
  e.modify i fun b => ⟨b.val ^^^ d⟩

/-- Known answers (Python model). -/
def knownAnswers : List TestCase := [
  ⟨"tag of the empty secret", tagHex "" == "eca5f229ffe83357b3891ab44f501edd"⟩,
  ⟨"tag of \"A\"", tagHex "A" == "ec98886e0b21bde440479300486a639d"⟩,
  ⟨"tag of \"send 100 to bob\"", tagHex "send 100 to bob" == "6eb52161fd03e4e016bc9550a3f702f7"⟩,
  ⟨"tag of bytes 0..39 (3 blocks)",
    Tower.hex (tag (gs ((List.range 40).map (·.toUInt8))) key) == "7bb05674040e41e5b75758c405a453ed"⟩
]

/-- `chooseD`: odd, `gcd(D + 1, 255) = 1`, within 9 of `d`, and a few exact values. -/
def exponent : List TestCase := [
  ⟨"chooseD 0..2000 meets its spec", (List.range 2001).all fun d =>
    let D := chooseD d
    D % 2 == 1 && Nat.gcd (D + 1) 255 == 1 && d ≤ D && D ≤ d + 9⟩,
  ⟨"chooseD 1 = 1, 2 = 3, 4 = 7 (D + 1 = 6 shares 3 with 255)",
    chooseD 1 == 1 && chooseD 2 == 3 && chooseD 4 == 7⟩,
  ⟨"chooseD 65536 = 65541 (a 1 MiB secret)", chooseD 65536 == 65541⟩
]

/-- Round trips and refusals. -/
def roundTrips : List TestCase :=
  let lens := [0, 1, 15, 16, 17, 31, 32, 33, 100, 255, 1000]
  [ ⟨"decode (encode s x) = s for lengths 0 … 1000", lens.all fun n =>
      let (s, x) := sample (n.toUInt32 + 7) n
      decode (encode s x) == some s⟩,
    ⟨"encode adds 32 bytes", lens.all fun n =>
      let (s, x) := sample (n.toUInt32 + 7) n
      (encode s x).length == n + 32⟩,
    ⟨"too short (< 32 bytes) is refused", decode (gs (List.replicate 31 0)) == none⟩,
    ⟨"one changed byte anywhere is refused (secret, key or tag)",
      let (s, x) := sample 99 40
      let e := encode s x
      (List.range e.length).all fun i => decode (flip i 0x01 e) == none⟩,
    ⟨"scaling every byte by a ≠ 1 is refused (a = 2 … 255)",
      let (s, x) := sample 123 48
      let e := encode s x
      (List.range 254).all fun j => decode (scaleAll ⟨(j + 2).toUInt8⟩ e) == none⟩,
    ⟨"scaling plus an offset is refused",
      let (s, x) := sample 5 20
      let e := encode s x
      [2, 3, 0x53].all fun a => decode (flip 3 0x80 (scaleAll ⟨a⟩ e)) == none⟩,
    ⟨"the textbook exponent attack does not pass: block 3 only, scaled by an order-3 element",
      -- With D = 5 (D + 1 = 6), scaling by an `a` of order 3 would pass for every key. `chooseD 3`
      -- is 3 (D + 1 = 4), so here it must be refused.
      let a : GF256 := ⟨0xbc⟩
      let s := List.replicate 32 (0 : GF256) ++ gs [0x12, 0x34] ++ List.replicate 14 0
      let x := (sample 8 0).2
      a * a * a == 1 && decode (scaleAll a (encode s x)) == none⟩ ]

/-- Run all AMD tests and return the number of failures. -/
def run : IO Nat := runTests "amd" (knownAnswers ++ exponent ++ roundTrips)

end QedShare.Tests.Amd
