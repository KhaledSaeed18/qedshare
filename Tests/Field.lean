import QedShare.Field
import Tests.Harness

/-!
# Field tests

Known-answer tests from FIPS 197 (AES) §4.2, plus exhaustive runtime checks over all inputs.
The exhaustive checks repeat facts that are already proven; they guard the *compiled* code
(the compiler, not just the kernel, must agree).
-/

namespace QedShare.Tests.Field

open QedShare GF256

/-- Shorthand: a field element from a byte literal. -/
def g (b : UInt8) : GF256 := ⟨b⟩

/-- All 256 field elements. -/
def all : List GF256 := (List.range 256).map (fun n => ⟨n.toUInt8⟩)

/-- Known-answer tests (FIPS 197 §4.2 and the AES S-box inverse table). -/
def knownAnswers : List TestCase := [
  ⟨"xtime 57 = ae (FIPS 197 4.2.1)", xtime 0x57 == 0xae⟩,
  ⟨"xtime ae = 47", xtime 0xae == 0x47⟩,
  ⟨"xtime 47 = 8e", xtime 0x47 == 0x8e⟩,
  ⟨"xtime 8e = 07", xtime 0x8e == 0x07⟩,
  ⟨"57 * 83 = c1 (FIPS 197 4.2)", g 0x57 * g 0x83 == g 0xc1⟩,
  ⟨"57 * 13 = fe (FIPS 197 4.2.1)", g 0x57 * g 0x13 == g 0xfe⟩,
  ⟨"inv 53 = ca", inv (g 0x53) == g 0xca⟩,
  ⟨"inv 01 = 01", inv (g 0x01) == g 0x01⟩,
  ⟨"inv 00 = 00 (convention)", inv (g 0x00) == g 0x00⟩
]

/-- Exhaustive checks over all inputs, run on the compiled code. -/
def exhaustive : List TestCase := [
  ⟨"mul = mulSpec on all 65536 pairs",
    all.all fun a => all.all fun b => a * b == mulSpec a b⟩,
  ⟨"a * inv a = 1 for all a ≠ 0",
    all.all fun a => a == 0 || a * inv a == 1⟩,
  ⟨"mul is commutative on all pairs",
    all.all fun a => all.all fun b => a * b == b * a⟩
]

/-- Run all field tests and return the number of failures. -/
def run : IO Nat := runTests "field" (knownAnswers ++ exhaustive)

end QedShare.Tests.Field
