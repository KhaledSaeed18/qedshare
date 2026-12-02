/-!
# Deterministic pseudo-random bytes for tests

A tiny xorshift generator so round-trip tests are reproducible. **Tests only**: the CLI uses the
operating system's random number generator.
-/

namespace QedShare.Tests

/-- One xorshift32 step. -/
def xorshift (s : UInt32) : UInt32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- `n` pseudo-random bytes from `seed`, and the next seed. -/
def randBytes (seed : UInt32) : Nat → List UInt8 × UInt32
  | 0 => ([], seed)
  | n + 1 =>
    let s := xorshift seed
    let (rest, s') := randBytes s n
    (s.toUInt8 :: rest, s')

end QedShare.Tests
