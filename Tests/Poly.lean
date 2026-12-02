import QedShare.Poly
import Tests.Harness
import Tests.Rng

/-!
# Polynomial tests

Round trips for Lagrange interpolation: take a random polynomial `f` of degree `< m`, evaluate it
at `m` distinct nonzero points, and check that interpolating at `0` gives back `f(0)`.
This is tested here and proved in `proofs/` (`interpolate_correct`).
-/

namespace QedShare.Tests.Poly

open QedShare QedShare.Poly

/-- Points `1 … m` shifted by `offset` (wrapping inside `1 … 255`, so they stay distinct and
nonzero for `m ≤ 255`). -/
def points (m offset : Nat) : List GF256 :=
  (List.range m).map fun i => ⟨((i + offset) % 255 + 1).toUInt8⟩

/-- One interpolation round trip with `m` points and a seed. -/
def roundTrip (m offset : Nat) (seed : UInt32) : Bool :=
  let (coeffs, _) := randBytes seed m
  let f : Poly := coeffs.map GF256.mk
  let xs := points m offset
  let ys := xs.map (eval f)
  interpolateAtZero xs ys == eval f 0

/-- Interpolation through more points than needed (`m > deg + 1`) still works. -/
def roundTripExtra (deg m : Nat) (seed : UInt32) : Bool :=
  let (coeffs, _) := randBytes seed (deg + 1)
  let f : Poly := coeffs.map GF256.mk
  let xs := points m 7
  interpolateAtZero xs (xs.map (eval f)) == eval f 0

/-- All polynomial tests. -/
def cases : List TestCase :=
  [ ⟨"eval [] = 0", eval [] ⟨5⟩ == 0⟩,
    ⟨"vanishing [3,7] is 1 at 0", eval (vanishing [⟨3⟩, ⟨7⟩]) 0 == 1⟩,
    ⟨"vanishing [3,7] is 0 at 3 and 7",
      eval (vanishing [⟨3⟩, ⟨7⟩]) ⟨3⟩ == 0 && eval (vanishing [⟨3⟩, ⟨7⟩]) ⟨7⟩ == 0⟩,
    ⟨"horner = sum of powers on random polys",
      (List.range 50).all fun i =>
        let (cs, _) := randBytes (i.toUInt32 * 7919 + 1) 10
        let p : Poly := cs.map GF256.mk
        let x : GF256 := ⟨(i * 37 + 1).toUInt8⟩
        eval p x == sumPowers p 0 x⟩ ] ++
  ((List.range 40).map fun i =>
    let m := i % 12 + 1
    ⟨s!"interpolate round trip m={m} seed={i}", roundTrip m (i * 13) (i.toUInt32 * 2654435761 + 1)⟩) ++
  [ ⟨"interpolate with 255 points", roundTrip 255 0 12345⟩,
    ⟨"interpolate with extra points (deg 2, 6 points)", roundTripExtra 2 6 99⟩ ]

/-- Run all polynomial tests and return the number of failures. -/
def run : IO Nat := runTests "poly" cases

end QedShare.Tests.Poly
