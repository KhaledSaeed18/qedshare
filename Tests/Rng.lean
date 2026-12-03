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

/-- Loop for `randBytes`: bytes produced so far are in `acc`. -/
def randBytesAux (seed : UInt32) (acc : Array UInt8) : Nat → List UInt8 × UInt32
  | 0 => (acc.toList, seed)
  | n + 1 =>
    let s := xorshift seed
    randBytesAux s (acc.push s.toUInt8) n

/-- `n` pseudo-random bytes from `seed`, and the next seed. A loop, so it also works for
megabyte-sized test inputs. -/
def randBytes (seed : UInt32) (n : Nat) : List UInt8 × UInt32 := randBytesAux seed #[] n

end QedShare.Tests
