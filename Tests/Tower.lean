import QedShare.Field
import QedShare.Encoding.Hex
import Tests.Harness
import Tests.Rng

/-!
# Tower field tests (GF(2¹⁶) … GF(2¹²⁸))

Known answers computed by an independent Python model of the same tower, the trace of each
step's constant (it must be 1), and field laws on pseudo-random elements, run on the compiled code.
-/

namespace QedShare.Tests.Tower

open QedShare

/-- A GF(2¹²⁸) element from 32 hex digits (lowest coordinate first). -/
def h128 (s : String) : GF2_128 :=
  ByteCoords.ofBytes (((Hex.decode s.toList).getD []).map GF256.mk)

/-- The 16 bytes of a GF(2¹²⁸) element as hex. -/
def hex (x : GF2_128) : String :=
  String.ofList (Hex.encode ((ByteCoords.toBytes x).map (·.val)))

/-- `a * b = p`, all in hex. -/
def kat (a b p : String) : TestCase := ⟨s!"{a} * {b}", hex (h128 a * h128 b) == p⟩

/-- `x` multiplied by itself `2^n` times, i.e. `x^(2^n)`. -/
def frob {K : Type} [Mul K] : Nat → K → K
  | 0, x => x
  | n + 1, x => let y := frob n x; y * y

/-- `a ∈ GF(2⁸)` as an element of GF(2¹²⁸). -/
def embed (a : GF256) : GF2_128 := ⟨⟨⟨⟨a, 0⟩, 0⟩, 0⟩, 0⟩

/-- Pseudo-random GF(2¹²⁸) elements. -/
def samples : List GF2_128 :=
  let (bs, _) := randBytes 0x5eed128 (16 * 12)
  (List.range 12).map fun i => ByteCoords.ofBytes (((bs.drop (16 * i)).take 16).map GF256.mk)

/-- Known answers from the Python model. -/
def knownAnswers : List TestCase := [
  kat "edbf88465f03aded29ab14c256e7d850" "56791a384320c434956872d72c886bcb"
      "6be830f7e1bb2f24de452496b71c4763",
  kat "8fae166602d21cc1fb470c79d939013e" "6567a9042a44082bfe65d723cb622f4a"
      "b41997f42583b38fa471d58cdc092c03",
  kat "58151b8a4c89113ece795216bb2cb138" "bbe76bcd6509c2a800dd396d71e38aa6"
      "5d57aeca7cdba39816a286cd8450300d",
  kat "2d9d91341c0dc3dbfeb17f21d97631cd" "bebd479457840f195886543d4b06181f"
      "da57182b1daabfb71f9cdc261882872e",
  ⟨"GF(2^16): 5783 * 1301 = 35a2",
    ((⟨⟨0x57⟩, ⟨0x83⟩⟩ : GF2_16) * ⟨⟨0x13⟩, ⟨0x01⟩⟩) == ⟨⟨0x35⟩, ⟨0xa2⟩⟩⟩
]

/-- Each step's constant has trace 1 over GF(2), so each `y² + y + c` is irreducible. -/
def traces : List TestCase := [
  ⟨"trace c1 = 1 in GF(2^8)", trace 8 (TowerStep.c : GF256) == 1⟩,
  ⟨"trace c2 = 1 in GF(2^16)", trace 16 (TowerStep.c : GF2_16) == 1⟩,
  ⟨"trace c3 = 1 in GF(2^32)", trace 32 (TowerStep.c : GF2_32) == 1⟩,
  ⟨"trace c4 = 1 in GF(2^64)", trace 64 (TowerStep.c : GF2_64) == 1⟩
]

/-- Field laws and byte facts on pseudo-random elements. -/
def laws : List TestCase :=
  let xs := samples
  let pairs := xs.zip (xs.drop 1 ++ xs.take 1)
  let triples := pairs.zip (xs.drop 2 ++ xs.take 2)
  [ ⟨"mul is commutative", pairs.all fun (a, b) => a * b == b * a⟩,
    ⟨"mul is associative", triples.all fun ((a, b), c) => (a * b) * c == a * (b * c)⟩,
    ⟨"mul distributes over add", triples.all fun ((a, b), c) => a * (b + c) == a * b + a * c⟩,
    ⟨"1 is the identity", xs.all fun a => a * 1 == a⟩,
    ⟨"x^(2^128) = x (Frobenius)", (xs.take 3).all fun a => frob 128 a == a⟩,
    ⟨"x^(2^64) ≠ x for a generic x (not in GF(2^64))", frob 64 (xs.headD 0) != xs.headD 0⟩,
    ⟨"scaling every byte = multiplying by the embedded byte",
      xs.all fun x => [0, 1, 2, 0x20, 0x53, 0xff].all fun a =>
        ByteCoords.scale (⟨a⟩ : GF256) x == embed ⟨a⟩ * x⟩,
    ⟨"bytes round trip", xs.all fun x => ByteCoords.ofBytes (ByteCoords.toBytes x) == x⟩,
    ⟨"16 bytes", xs.all fun x => (ByteCoords.toBytes x).length == 16⟩ ]

/-- Run all tower tests and return the number of failures. -/
def run : IO Nat := runTests "tower" (knownAnswers ++ traces ++ laws)

end QedShare.Tests.Tower
