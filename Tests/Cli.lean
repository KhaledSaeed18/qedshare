import QedShareCli.Args
import QedShareCli.Pipeline
import Tests.Harness
import Tests.Rng

/-!
# CLI tests

Argument parsing and the pure split → share strings → combine pipeline, without any IO.
Includes the forgery from [README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares): a shareholder who changes
their own share so that `combine` returns a chosen different secret. On old `qs1` shares, with
exactly `k` shares it passes every CRC check (the documented limit of `qs1`); on `qs2` shares the
AMD tag refuses it, and so it does for a share whose index was changed. With `k + 1` shares it is
refused in both formats, and with `k + 2` the forged share is named.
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

/-- Change character `i` (to `0`, or to `1` if it already is `0`). -/
def damage (s : String) (i : Nat) : String :=
  String.ofList (s.toList.set i (if s.toList[i]? == some '0' then '1' else '0'))

/-- Split with deterministic "randomness" into the given form (and format, `qs2` by default). -/
def sharesOf (form : ShareForm) (k n : Nat) (secret : List UInt8) (seed : UInt32)
    (fmt : Encoding.Fmt := .v2) : List String :=
  let (random, s') := randBytes seed (randomBytesNeeded k secret.length fmt)
  let (setId, _) := randBytes s' 4
  match makeShares k n secret random setId form fmt with
  | .ok s => s | .error _ => []

/-- Shares of a fixed 2-of-3 split of "abc", and of a different split. -/
def sharesA : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 1 (randomBytesNeeded 2 3)).1 [1, 2, 3, 4] with
  | .ok s => s | .error _ => []

/-- Shares of another 2-of-3 split of "abc". -/
def sharesB : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 2 (randomBytesNeeded 2 3)).1 [5, 6, 7, 8] with
  | .ok s => s | .error _ => []

/-- The forgery from [README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares). The holder of hex share `s`
(index `x₁`) wants `combine` with the
share at index `x₂` to return `secret ⊕ ds`. Reconstruction is linear (changing share `x₁` by
`δ` changes the result by `λ·δ`, `λ = x₂ / (x₁ + x₂)`) and CRC-32 is affine, so they can fix up
the secret tag too, then re-encode the share with a correct checksum. They never see the
secret. On a `qs2` share the AMD tag cannot be fixed up this way (the forger does not know the
key), so only the secret bytes are changed. -/
def forge (s : String) (x2 : GF256) (ds : List UInt8) : String :=
  match Encoding.decode s with
  | .error _ => s
  | .ok r =>
    let delta := match r.fmt with
      | .v1 =>
        let len := r.share.ys.length - 4
        (ds ++ Crc32.toBytes (Crc32.crc32 ds ^^^ Crc32.crc32 (List.replicate len 0))).map GF256.mk
      | .v2 => (ds ++ List.replicate 32 0).map GF256.mk
    let x1 := r.share.x
    let w := GF256.inv (x2 * GF256.inv (x1 + x2))
    encodeRecord .hex
      { r with share := { r.share with
          ys := List.zipWith (fun y d => y + d * w) r.share.ys delta } }

/-- Give a share a different index (re-encoded with a correct checksum). Combined with exactly
`k` shares, this turns the rebuilt bytes `E` into `a·E + β` with `a ≠ 1`. -/
def relabel (s : String) (x : GF256) : String :=
  match Encoding.decode s with
  | .error _ => s
  | .ok r => encodeRecord .hex { r with share := { r.share with x := x } }

/-- A 2-of-4 split of "send 100 to bob" (`qs2`). -/
def sharesC : List String := sharesOf .hex 2 4 "send 100 to bob".toUTF8.toList 33

/-- The same secret split into old `qs1` shares. -/
def sharesC1 : List String := sharesOf .hex 2 4 "send 100 to bob".toUTF8.toList 33 .v1

/-- The change that turns "100" into "900". -/
def d900 : List UInt8 := (List.replicate 15 0).set 5 (('1'.toNat ^^^ '9'.toNat).toUInt8)

/-- Share 1 of `sharesC`, forged to turn "100" into "900" when combined with share 2. -/
def forgedC : String := forge sharesC[0]! ⟨2⟩ d900

/-- The same forgery on the `qs1` shares. -/
def forgedC1 : String := forge sharesC1[0]! ⟨2⟩ d900

/-- All CLI tests. -/
def cases : List TestCase :=
  [ ⟨"args: no arguments shows help", okEq (parseArgs []) .help⟩,
    ⟨"args: split long flags",
      okEq (parseArgs ["split", "--threshold", "3", "--shares", "5"]) (.split 3 5 none none .hex)⟩,
    ⟨"args: split short flags + files",
      okEq (parseArgs ["split", "-k", "2", "-n", "4", "--in", "s.bin", "--out-dir", "d"])
        (.split 2 4 (some "s.bin") (some "d") .hex)⟩,
    ⟨"args: split --words",
      okEq (parseArgs ["split", "-k", "2", "-n", "3", "--words"]) (.split 2 3 none none .words)⟩,
    ⟨"args: convert --words with files",
      okEq (parseArgs ["convert", "--words", "a", "b"]) (.convert .words ["a", "b"])⟩,
    ⟨"args: convert --hex from stdin", okEq (parseArgs ["convert", "--hex"]) (.convert .hex [])⟩,
    ⟨"args: convert needs exactly one form",
      (parseArgs ["convert"]).toBool == false &&
        (parseArgs ["convert", "--words", "--hex"]).toBool == false⟩,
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
    ⟨"words: 2-of-3 round trip",
      let ws := sharesOf .words 2 3 "abc".toUTF8.toList 11
      okEq (recoverSecret [("a", ws[0]!), ("b", ws[2]!)]) "abc".toUTF8.toList⟩,
    ⟨"words: 3-of-5 round trip of a 223-byte secret (the limit)",
      let secret := (randBytes 31 223).1
      let ws := sharesOf .words 3 5 secret 12
      okEq (recoverSecret [("a", ws[4]!), ("b", ws[0]!), ("c", ws[2]!)]) secret⟩,
    ⟨"words: a 224-byte secret is refused",
      errContains (makeShares 2 3 (List.replicate 224 1) (randBytes 1 600).1 [0, 0, 0, 0] .words)
        "at most 223 bytes"⟩,
    ⟨"words: old qs1 shares still hold 251 bytes",
      let secret := (randBytes 32 251).1
      let ws := sharesOf .words 2 3 secret 12 .v1
      okEq (recoverSecret [("a", ws[2]!), ("b", ws[0]!)]) secret⟩,
    ⟨"words: hex and word shares of one split combine together",
      let hs := sharesOf .hex 2 3 "mixed".toUTF8.toList 13
      let ws := sharesOf .words 2 3 "mixed".toUTF8.toList 13
      okEq (recoverSecret [("a", hs[0]!), ("b", ws[1]!)]) "mixed".toUTF8.toList⟩,
    ⟨"convert: hex → words → hex gives the same shares",
      let hs := sharesOf .hex 3 4 "round".toUTF8.toList 14
      let labelled := hs.map ("s", ·)
      match convertShares .words labelled with
      | .error _ => false
      | .ok ws => okEq (convertShares .hex (ws.map ("s", ·))) hs⟩,
    ⟨"convert: words → hex equals splitting to hex directly",
      okEq (convertShares .hex ((sharesOf .words 2 2 [7, 8, 9] 15).map ("s", ·)))
        (sharesOf .hex 2 2 [7, 8, 9] 15)⟩,
    ⟨"convert: a share of a secret over 251 bytes stays hex",
      errContains (convertShares .words
        ((sharesOf .hex 2 2 (List.replicate 300 5) 16).map ("s", ·))) "too long for words"⟩,
    ⟨"convert: a damaged share is rejected, not converted",
      (convertShares .words [("s", damage sharesA[0]! 20)]).toBool == false⟩,
    ⟨"words: unknown word error names the position, not the word",
      let ws := sharesOf .words 2 2 [1, 2, 3] 17
      let bad := " ".intercalate (((ws[0]!).splitOn " ").set 2 "secretword")
      match recoverSecret [("a", bad), ("b", ws[1]!)] with
      | .ok _ => false
      | .error msg => (msg.splitOn "word 3").length > 1 && (msg.splitOn "secretword").length == 1⟩,
    ⟨"detect: hex vs words",
      looksHex "qs1-00-11" && looksHex "qs2-00-11" && !looksHex "acid device wagon" &&
        !looksHex "abandon"⟩,
    ⟨"pipeline: whitespace around shares is fine",
      okEq (recoverSecret [("a", "  " ++ sharesA[0]! ++ "\n"), ("b", sharesA[1]!)])
        "abc".toUTF8.toList⟩,
    ⟨"qs1: forgery with exactly k shares still passes (the documented limit of qs1)",
      okEq (recoverSecret [("f", forgedC1), ("b", sharesC1[1]!)]) "send 900 to bob".toUTF8.toList⟩,
    ⟨"qs1: forgery with k + 1 shares is refused",
      errContains (recoverSecret [("f", forgedC1), ("b", sharesC1[1]!), ("c", sharesC1[2]!)])
        "wrong or forged"⟩,
    ⟨"qs1: genuine shares round trip",
      okEq (recoverSecret [("c", sharesC1[2]!), ("a", sharesC1[0]!)]) "send 100 to bob".toUTF8.toList⟩,
    ⟨"qs2: split writes qs2", sharesC.all (·.startsWith "qs2-")⟩,
    ⟨"qs2: forgery with exactly k shares is refused (AMD tag)",
      errContains (recoverSecret [("f", forgedC), ("b", sharesC[1]!)]) "forged"⟩,
    ⟨"qs2: forgery with exactly k shares, in either order, is refused",
      errContains (recoverSecret [("b", sharesC[1]!), ("f", forgedC)]) "integrity check failed"⟩,
    ⟨"qs2: a share with a changed index is refused with exactly k shares",
      ([5, 9, 77, 255] : List UInt8).all fun x =>
        errContains (recoverSecret [("r", relabel sharesC[0]! ⟨x⟩), ("b", sharesC[1]!)])
          "integrity check failed"⟩,
    ⟨"qs1: a share with a changed index is refused too (CRC tag, by chance 2^-32)",
      errContains (recoverSecret [("r", relabel sharesC1[0]! ⟨5⟩), ("b", sharesC1[1]!)])
        "integrity check failed"⟩,
    ⟨"qs1 and qs2 shares cannot be mixed (same set id, relabelled format)",
      let asQs2 := match Encoding.decode sharesC1[1]! with
        | .ok r => encodeRecord .hex { r with fmt := .v2 }
        | .error _ => ""
      errContains (recoverSecret [("a", sharesC1[0]!), ("b", asQs2)]) "mix the qs1 and qs2"⟩,
    ⟨"forgery with k + 1 shares is refused",
      errContains (recoverSecret [("f", forgedC), ("b", sharesC[1]!), ("c", sharesC[2]!)])
        "wrong or forged"⟩,
    ⟨"forgery with k + 1 shares: too few to name the odd one out",
      !errContains (recoverSecret [("f", forgedC), ("b", sharesC[1]!), ("c", sharesC[2]!)])
        "odd one out"⟩,
    ⟨"forgery with k + 2 shares: the forged share is named",
      errContains (recoverSecret [("b", sharesC[1]!), ("forged.txt", forgedC), ("c", sharesC[2]!),
        ("d", sharesC[3]!)]) "forged.txt is the odd one out"⟩,
    ⟨"forgery with k + 2 shares: named also when it is last",
      errContains (recoverSecret [("b", sharesC[1]!), ("c", sharesC[2]!), ("d", sharesC[3]!),
        ("forged.txt", forgedC)]) "forged.txt is the odd one out"⟩,
    ⟨"forgery converted to words: still named",
      match convertShares .words [("f", forgedC)] with
      | .ok [w] => errContains (recoverSecret [("b", sharesC[1]!), ("words.txt", w),
          ("d", sharesC[3]!), ("c", sharesC[2]!)]) "words.txt is the odd one out"
      | _ => false⟩,
    ⟨"two forged shares among k + 2: still refused",
      let f2 := forge sharesC[2]! ⟨4⟩ ((List.replicate 15 0).set 0 1)
      match recoverSecret [("f", forgedC), ("b", sharesC[1]!), ("g", f2), ("d", sharesC[3]!)] with
      | .ok _ => false
      | .error msg => (msg.splitOn "wrong or forged").length > 1⟩,
    ⟨"forgery error messages never contain the secret",
      match recoverSecret [("b", sharesC[1]!), ("f", forgedC), ("c", sharesC[2]!),
        ("d", sharesC[3]!)] with
      | .ok _ => false
      | .error msg => (msg.splitOn "send").length == 1 && (msg.splitOn "bob").length == 1⟩ ] ++
  ((List.range 25).map fun i =>
    let k := i % 5 + 2
    let n := k + i % 3
    ⟨s!"pipeline: random round trip {i}",
      pipelineRoundTrip k n (randBytes (i.toUInt32 + 100) (i + 1)).1 (i.toUInt32 * 3 + 1)
        ((List.range n).take k)⟩)

/-- Run all CLI tests and return the number of failures. -/
def run : IO Nat := runTests "cli" cases

end QedShare.Tests.Cli
