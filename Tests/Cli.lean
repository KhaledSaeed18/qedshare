import QedShareCli.Args
import QedShareCli.Pipeline
import Tests.Harness
import Tests.Rng

/-!
# CLI tests

Argument parsing and the pure split → share strings → combine pipeline, without any IO.
-/

namespace QedShare.Tests.Cli

open QedShare QedShare.Cli

/-- `true` if `e` succeeded with exactly `v`. -/
def okEq {ε α : Type} [BEq α] (e : Except ε α) (v : α) : Bool :=
  match e with
  | .ok a => a == v
  | .error _ => false

/-- Split with deterministic "randomness", then recover from the shares at `pick`. -/
def pipelineRoundTrip (k n : Nat) (secret : List UInt8) (seed : UInt32) (pick : List Nat) : Bool :=
  let (random, s') := randBytes seed (randomBytesNeeded k secret.length)
  let (setId, _) := randBytes s' 4
  match makeShares k n secret random setId with
  | .error _ => false
  | .ok shares =>
    let chosen := pick.filterMap fun i => shares[i]?.map (s!"share {i}", ·)
    okEq (recoverSecret chosen) secret

/-- `true` if the pipeline rejects these share strings. -/
def rejects (inputs : List String) : Bool :=
  match recoverSecret (inputs.map ("t", ·)) with
  | .error _ => true
  | .ok _ => false

/-- `true` if `e` failed with a message containing `part`. -/
def errContains {α : Type} (e : Except String α) (part : String) : Bool :=
  match e with
  | .ok _ => false
  | .error msg => (msg.splitOn part).length > 1

/-- Shares of a fixed 2-of-3 split of "abc", and of a different split. -/
def sharesA : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 1 20).1 [1, 2, 3, 4] with
  | .ok s => s | .error _ => []

def sharesB : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 2 20).1 [5, 6, 7, 8] with
  | .ok s => s | .error _ => []

/-- All CLI tests. -/
def cases : List TestCase :=
  [ ⟨"args: no arguments shows help", okEq (parseArgs []) .help⟩,
    ⟨"args: split long flags",
      okEq (parseArgs ["split", "--threshold", "3", "--shares", "5"]) (.split 3 5 none none)⟩,
    ⟨"args: split short flags + files",
      okEq (parseArgs ["split", "-k", "2", "-n", "4", "--in", "s.bin", "--out-dir", "d"])
        (.split 2 4 (some "s.bin") (some "d"))⟩,
    ⟨"args: split without threshold is an error",
      (parseArgs ["split", "--shares", "5"]).toBool == false⟩,
    ⟨"args: non-numeric threshold is an error",
      (parseArgs ["split", "-k", "x", "-n", "5"]).toBool == false⟩,
    ⟨"args: unknown command is an error", (parseArgs ["frobnicate"]).toBool == false⟩,
    ⟨"args: combine with files", okEq (parseArgs ["combine", "a", "b"]) (.combine ["a", "b"])⟩,
    ⟨"args: split --help shows help", okEq (parseArgs ["split", "--help"]) .help⟩,
    ⟨"args: split -k 2 -h shows help", okEq (parseArgs ["split", "-k", "2", "-h"]) .help⟩,
    ⟨"args: combine --help shows help", okEq (parseArgs ["combine", "--help"]) .help⟩,
    ⟨"pipeline: 2-of-3 round trip", pipelineRoundTrip 2 3 "abc".toUTF8.toList 1 [0, 2]⟩,
    ⟨"pipeline: 5-of-9 round trip", pipelineRoundTrip 5 9 (randBytes 77 100).1 3 [8, 1, 6, 3, 4]⟩,
    ⟨"pipeline: empty secret rejected", (makeShares 2 3 [] [] [0, 0, 0, 0]).toBool == false⟩,
    ⟨"pipeline: bad parameters rejected",
      (makeShares 1 3 [1] (randBytes 1 10).1 [0, 0, 0, 0]).toBool == false⟩,
    ⟨"pipeline: shares from two splits rejected", rejects [sharesA[0]!, sharesB[1]!]⟩,
    ⟨"pipeline: too few shares rejected", rejects [sharesA[0]!]⟩,
    ⟨"pipeline: garbage rejected", rejects ["hello", "world"]⟩,
    ⟨"pipeline: secret over 1 MiB rejected",
      errContains (makeShares 2 3 (List.replicate (maxSecretBytes + 1) 7) [] [0, 0, 0, 0])
        "too large"⟩,
    ⟨"pipeline: over-long share rejected before decoding",
      errContains (recoverSecret [("a", String.ofList (List.replicate (maxShareChars + 1) 'a')),
        ("b", sharesA[1]!)]) "too long"⟩,
    ⟨"pipeline: 1 MiB secret round trip (limit; guards against quadratic code)",
      pipelineRoundTrip 2 3 (randBytes 5 maxSecretBytes).1 9 [2, 0]⟩,
    ⟨"pipeline: whitespace around shares is fine",
      okEq (recoverSecret [("a", "  " ++ sharesA[0]! ++ "\n"), ("b", sharesA[1]!)])
        "abc".toUTF8.toList⟩ ] ++
  ((List.range 25).map fun i =>
    let k := i % 5 + 2
    let n := k + i % 3
    ⟨s!"pipeline: random round trip {i}",
      pipelineRoundTrip k n (randBytes (i.toUInt32 + 100) (i + 1)).1 (i.toUInt32 * 3 + 1)
        ((List.range n).take k)⟩)

/-- Run all CLI tests and return the number of failures. -/
def run : IO Nat := runTests "cli" cases

end QedShare.Tests.Cli
