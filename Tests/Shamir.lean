import QedShare.Shamir
import Tests.Harness
import Tests.Rng

/-!
# Shamir tests

Round trips `combine (split s) = s` over many secrets and parameters, combining from different
subsets of shares, plus negative tests (too few shares, duplicates, `x = 0`, bad parameters,
badly shaped randomness), and the consistency check on extra shares ([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)): a changed
share is rejected whenever at least `k` genuine shares are given with it.
-/

namespace QedShare.Tests.Shamir

open QedShare QedShare.Shamir QedShare.Poly

/-- Random coefficients of the right shape: `len` lists of `k − 1` coefficients. -/
def randFor (k len : Nat) (seed : UInt32) : List Poly :=
  let (bytes, _) := randBytes seed (len * (k - 1))
  (List.range len).map fun b => ((bytes.drop (b * (k - 1))).take (k - 1)).map GF256.mk

/-- Split then combine using the shares at positions `pick` (indices into the share list). -/
def roundTrip (k n : Nat) (secret : List UInt8) (seed : UInt32) (pick : List Nat) : Bool :=
  match Params.mk? k n with
  | none => false
  | some p =>
    let s := secret.map GF256.mk
    match split p s (randFor k s.length seed) with
    | .error _ => false
    | .ok shares =>
      let chosen := pick.filterMap (shares[·]?)
      match combine k chosen with
      | .ok s' => s' == s
      | .error _ => false

/-- `true` if `combine` returns this error. -/
def failsWith (k : Nat) (shares : List Share) (e : CombineError) : Bool :=
  match combine k shares with
  | .error e' => e' == e
  | .ok _ => false

/-- The shares of a fixed small split (k = 3, n = 5), for negative tests. -/
def sampleShares : List Share :=
  match Params.mk? 3 5 with
  | none => []
  | some p =>
    match split p ([1, 2, 3].map GF256.mk) (randFor 3 3 42) with
    | .ok shares => shares
    | .error _ => []

/-- The shares of a `k`-of-`n` split of `secret` (empty if the parameters are invalid). -/
def splitShares (k n : Nat) (secret : List UInt8) (seed : UInt32) : List Share :=
  match Params.mk? k n with
  | none => []
  | some p =>
    let s := secret.map GF256.mk
    match split p s (randFor k s.length seed) with
    | .ok shares => shares
    | .error _ => []

/-- XOR byte `b` of a share's payload with `d` (a forged or damaged share when `d ≠ 0`). -/
def tamper (sh : Share) (b : Nat) (d : UInt8) : Share :=
  { sh with ys := sh.ys.modify b (· + GF256.mk d) }

/-- Change share number `i` of a list with `tamper`. -/
def tamperAt (shares : List Share) (i b : Nat) (d : UInt8) : List Share :=
  shares.modify i (tamper · b d)

/-- Random forgery tests: a `k`-of-`n` split, `m` shares given (`k < m ≤ n`), `bad` of them
changed (`bad ≤ m − k`, so at least `k` are genuine): `combine` must refuse. -/
def forgeryCase (i : Nat) (bad : Nat) : TestCase :=
  let k := i % 6 + 2
  let n := k + bad + i % 3
  let m := k + bad + i % (n - k - bad + 1)
  let len := i % 16 + 1
  let (secret, seed) := randBytes (i.toUInt32 * 131 + 7) len
  let (r, _) := randBytes seed (3 * bad)
  let shares := (splitShares k n secret (i.toUInt32 + 5)).take m
  let forged := (List.range bad).foldl (fun acc j =>
    let d := r.getD (3 * j) 1
    tamperAt acc ((r.getD (3 * j + 1) 0).toNat % m) ((r.getD (3 * j + 2) 0).toNat % len)
      (if d == 0 then 1 else d)) shares
  ⟨s!"forgery detected k={k} m={m} len={len} changed≤{bad}",
    failsWith k forged .inconsistent⟩

/-- All Shamir tests. -/
def cases : List TestCase :=
  [ ⟨"params 3-of-5 valid", (Params.mk? 3 5).isSome⟩,
    ⟨"params k = 1 rejected", (Params.mk? 1 5).isNone⟩,
    ⟨"params k > n rejected", (Params.mk? 6 5).isNone⟩,
    ⟨"params n = 256 rejected", (Params.mk? 2 256).isNone⟩,
    ⟨"params 255-of-255 valid", (Params.mk? 255 255).isSome⟩,
    ⟨"split rejects badly shaped randomness",
      match Params.mk? 3 5 with
      | some p => match split p [⟨1⟩] [[⟨1⟩]] with | .error _ => true | .ok _ => false
      | none => false⟩,
    ⟨"2-of-2 round trip", roundTrip 2 2 [0x42] 1 [0, 1]⟩,
    ⟨"3-of-5 using shares 1,3,5", roundTrip 3 5 "hello".toUTF8.toList 7 [0, 2, 4]⟩,
    ⟨"3-of-5 using shares 5,4,3 (any order)", roundTrip 3 5 "hello".toUTF8.toList 7 [4, 3, 2]⟩,
    ⟨"3-of-5 using all 5 shares", roundTrip 3 5 "hello".toUTF8.toList 7 [0, 1, 2, 3, 4]⟩,
    ⟨"255-of-255 round trip", roundTrip 255 255 [0, 1, 254, 255] 3 (List.range 255)⟩,
    ⟨"empty secret round trip", roundTrip 2 3 [] 5 [0, 2]⟩,
    ⟨"too few shares rejected", failsWith 3 (sampleShares.take 2) .tooFewShares⟩,
    ⟨"duplicate share rejected",
      failsWith 3 [sampleShares[0]!, sampleShares[0]!, sampleShares[1]!] .duplicateIndex⟩,
    ⟨"share with x = 0 rejected",
      failsWith 3 (⟨0, [⟨1⟩, ⟨2⟩, ⟨3⟩]⟩ :: sampleShares.take 2) .zeroIndex⟩,
    ⟨"payload length mismatch rejected",
      failsWith 3 (⟨⟨9⟩, [⟨1⟩]⟩ :: sampleShares.take 2) .lengthMismatch⟩,
    ⟨"combine alone cannot detect a wrong share set (why the secret tag exists)",
      match combine 3 [⟨⟨1⟩, [⟨5⟩]⟩, ⟨⟨2⟩, [⟨6⟩]⟩, ⟨⟨3⟩, [⟨7⟩]⟩] with
      | .ok _ => true | .error _ => false⟩,
    ⟨"interpolateAt a share's index gives that share's value",
      interpolateAt ⟨2⟩ [⟨1⟩, ⟨2⟩, ⟨3⟩] [⟨10⟩, ⟨20⟩, ⟨30⟩] == ⟨20⟩⟩,
    ⟨"interpolateAt 0 agrees with interpolateAtZero",
      interpolateAt 0 [⟨7⟩, ⟨9⟩, ⟨200⟩] [⟨1⟩, ⟨2⟩, ⟨3⟩]
        == interpolateAtZero [⟨7⟩, ⟨9⟩, ⟨200⟩] [⟨1⟩, ⟨2⟩, ⟨3⟩]⟩,
    ⟨"sameBytes: equal lists", sameBytes [⟨1⟩, ⟨2⟩] [⟨1⟩, ⟨2⟩]⟩,
    ⟨"sameBytes: last byte differs", !sameBytes [⟨1⟩, ⟨2⟩] [⟨1⟩, ⟨3⟩]⟩,
    ⟨"sameBytes: lengths differ", !sameBytes [⟨1⟩] [⟨1⟩, ⟨0⟩]⟩,
    ⟨"k + 1 genuine shares accepted (consistency check passes)",
      roundTrip 3 5 [1, 2, 3] 42 [0, 1, 2, 3]⟩,
    ⟨"changed share among the first k of k + 1 rejected as inconsistent",
      failsWith 3 (tamperAt (sampleShares.take 4) 0 1 0x80) .inconsistent⟩,
    ⟨"changed extra share (after the first k) rejected as inconsistent",
      failsWith 3 (tamperAt (sampleShares.take 4) 3 2 0x01) .inconsistent⟩,
    ⟨"two changed shares among k + 2 rejected as inconsistent",
      failsWith 3 (tamperAt (tamperAt sampleShares 1 0 7) 4 2 9) .inconsistent⟩,
    ⟨"a changed share among exactly k is not detected by combine (the documented limit)",
      match combine 3 (tamperAt (sampleShares.take 3) 0 1 0x80) with
      | .ok _ => true | .error _ => false⟩ ] ++
  ((List.range 40).map (forgeryCase · 1)) ++
  ((List.range 20).map (forgeryCase · 2)) ++
  ((List.range 60).map fun i =>
    let k := i % 6 + 2
    let n := k + i % 4
    let len := i % 17
    let (secret, _) := randBytes (i.toUInt32 * 977 + 3) len
    ⟨s!"random round trip k={k} n={n} len={len}",
      roundTrip k n secret (i.toUInt32 + 11) ((List.range n).reverse.take k)⟩)

/-- Run all Shamir tests and return the number of failures. -/
def run : IO Nat := runTests "shamir" cases

end QedShare.Tests.Shamir
