import Tests.Field
import Tests.Tower
import Tests.Poly
import Tests.Shamir
import Tests.Encoding
import Tests.Amd
import Tests.Cli

/-!
# Test driver

Run with `lake test`. Exits with the number of failed checks (0 = all passed).
-/

/-- Entry point of the test executable. -/
def main : IO UInt32 := do
  let mut failures := 0
  failures := failures + (← QedShare.Tests.Field.run)
  failures := failures + (← QedShare.Tests.Tower.run)
  failures := failures + (← QedShare.Tests.Poly.run)
  failures := failures + (← QedShare.Tests.Shamir.run)
  failures := failures + (← QedShare.Tests.Encoding.run)
  failures := failures + (← QedShare.Tests.Amd.run)
  failures := failures + (← QedShare.Tests.Cli.run)
  if failures == 0 then
    IO.println "all tests passed"
  else
    IO.eprintln s!"{failures} test(s) failed"
  return failures.toUInt32
