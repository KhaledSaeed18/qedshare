/-!
# Minimal test harness

A test is a name and a `Bool`. `runTests` prints each failure and returns the number of
failures, which becomes the exit code of `lake test`.
-/

namespace QedShare.Tests

/-- A named check: `ok = true` means the test passed. -/
structure TestCase where
  name : String
  ok : Bool

/-- Run a list of named checks, print failures and a summary, and return the failure count. -/
def runTests (suite : String) (cases : List TestCase) : IO Nat := do
  let failed := cases.filter (!·.ok)
  for t in failed do
    IO.eprintln s!"FAIL [{suite}] {t.name}"
  IO.println s!"[{suite}] {cases.length - failed.length}/{cases.length} passed"
  return failed.length

end QedShare.Tests
