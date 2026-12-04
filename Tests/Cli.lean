import QedShareCli.Args
import QedShareCli.Pipeline
import QedShareCli.LineCut
import QedShareCli.Fast
import QedShareCli.FastCombine
import QedShareCli.FastInfo
import Tests.Harness
import Tests.Rng

/-!
# CLI tests

Argument parsing, turning input text into share strings (`stdinShares`, `fileShares`), and the
pure split → share strings → combine pipeline (with `verify` and `info`), without any IO.
Includes the forgery from [README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares): a shareholder who changes
their own share so that `combine` returns a chosen different secret. On old `qs1` shares, with
exactly `k` shares it passes every CRC check (the documented limit of `qs1`); on `qs2` shares the
AMD tag refuses it, and so it does for a share whose index was changed. With `k + 1` shares it is
refused in both formats, and with `k + 2` the forged share is named. The cancel attack (forgers
with `k − 1` shares and a crafted index next to two honest shares) still beats `qs2` (the gap
documented in the README) and is refused by the share tokens of `qs3`.
-/

namespace QedShare.Tests.Cli

open QedShare QedShare.Cli QedShare.Shamir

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

/-- Split with deterministic "randomness" into the given form (and format, `qs3` by default). -/
def sharesOf (form : ShareForm) (k n : Nat) (secret : List UInt8) (seed : UInt32)
    (fmt : Encoding.Fmt := .v3) : List String :=
  let (random, s') := randBytes seed (randomBytesNeeded k secret.length fmt)
  let (setId, _) := randBytes s' 4
  match makeShares k n secret random setId form fmt with
  | .ok s => s | .error _ => []

/-- Shares of a fixed 2-of-3 split of "abc", and of a different split. -/
def sharesA : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 1 (randomBytesNeeded 2 3)).1 [1, 2, 3, 4] with
  | .ok s => s | .error _ => []

/-- Run `makeSharesBytes` (what the executable calls) on a byte array and `makeShares` (what the
theorems are about) on the same bytes, `extra` more or `short` fewer than needed. `true` if both
give the same result, and that result is a success exactly when `wantOk`.
(`makeSharesBytes_eq` proves they always agree; this checks the compiled code.) -/
def fastAgrees (k n : Nat) (secret : List UInt8) (seed : UInt32) (form : ShareForm)
    (fmt : Encoding.Fmt) (wantOk : Bool := true) (extra short : Nat := 0) : Bool :=
  let random := (randBytes seed (randomBytesNeeded k secret.length fmt + extra - short)).1
  match makeSharesBytes k n secret (ByteArray.mk random.toArray) [9, 8, 7, 6] form fmt,
      makeShares k n secret random [9, 8, 7, 6] form fmt with
  | .ok a, .ok b => wantOk && a == b && a.length == n
  | .error a, .error b => !wantOk && a == b
  | _, _ => false

/-- Run `recoverSecretBytes`, `verifySharesBytes` and `verifyPacked` (what the executable calls:
`recoverSecretBytes` is `recoverPacked` on the shares as `decodePacked` reads them) and
`recoverSecret` and `verifyShares` (what the theorems are about) on the same share strings.
`true` if each pair gives the same result, and that result is a success exactly when `wantOk`.
(`recoverSecretBytes_eq` proves they always agree; this checks the compiled code.) -/
def fastCombineAgrees (inputs : List (String × String)) (wantOk : Bool := true) : Bool :=
  (match recoverSecretBytes inputs, recoverSecret inputs with
    | .ok a, .ok b => wantOk && a.data.toList == b
    | .error a, .error b => !wantOk && a == b
    | _, _ => false) &&
  (match verifySharesBytes inputs, verifyShares inputs with
    | .ok a, .ok b => wantOk && a == b
    | .error a, .error b => !wantOk && a == b
    | _, _ => false) &&
  (match verifyPacked (decodeAll inputs), verifyShares inputs with
    | .ok a, .ok b => wantOk && a == b
    | .error a, .error b => !wantOk && a == b
    | _, _ => false)

/-- Run `decodePackedForm` (what the executable calls) and `looksHex` and `decodeShare` (what
the theorems are about) on the same text: `true` if they agree. (`decodePackedForm_eq` proves
they always do; this checks the compiled code, here on texts long enough for `decodeAscii`.) -/
def readerAgrees (s : String) : Bool :=
  let (hex, d) := decodePackedForm "l" s
  hex == looksHex (trimWs s) &&
    match d, decodeShare "l" s with
    | .ok p, .ok r => p.setId == r.setId && p.k == r.k && p.x == r.share.x &&
        p.fmt == r.fmt && p.token == r.token && p.ys == r.share.ys
    | .error a, .error b => a == b
    | _, _ => false

/-- Hex shares of a 12 kB secret (24,000 hex digits each), in the three formats. -/
def bigShares (fmt : Encoding.Fmt) : List String :=
  sharesOf .hex 2 2 (randBytes 91 12000).1 92 fmt

/-- Replace character `i` of `s` by `c`. -/
def setChar (s : String) (i : Nat) (c : Char) : String := String.ofList (s.toList.set i c)

/-- Run `describeSharesBytes` and `convertSharesBytes` (what the executable calls) and
`describeShares` and `convertShares` (what the theorems are about) on the same share strings.
`true` if each pair gives the same result. (`describeSharesBytes_eq` and `convertSharesBytes_eq`
prove they always agree; this checks the compiled code.) -/
def fastInfoAgrees (inputs : List (String × String)) : Bool :=
  (match describeSharesBytes inputs, describeShares inputs with
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false) &&
  ([ShareForm.hex, ShareForm.words].all fun form =>
    match convertSharesBytes form inputs, convertShares form inputs with
    | .ok a, .ok b => a == b.map String.toUTF8
    | .error a, .error b => a == b
    | _, _ => false)

/-- `stdinShares` and `fileShares` as they are specified: the text is cut at line feeds with
`splitOn`, blank lines are dropped, and the rest is as in `fileShareRanges`. The executable
works on byte ranges instead; the tests compare the two. -/
def numberedLinesRef (text : String) : List (Nat × String) :=
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  ((text.splitOn "\n").zipIdx.filter fun (l, _) => !(trimWs l).isEmpty).map fun (l, i) => (i + 1, l)

@[inherit_doc numberedLinesRef]
def stdinSharesRef (text : String) : List (String × String) :=
  (numberedLinesRef text).map fun (n, l) => (s!"stdin line {n}", l)

@[inherit_doc numberedLinesRef]
def fileSharesRef (name text : String) : List (String × String) :=
  let text' := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let lines := numberedLinesRef text
  let perLine := lines.map fun (n, l) => (s!"{name} line {n}", l)
  if lines.length ≤ 1 then [(name, text')]
  else if lines.all fun (_, l) => looksHex (trimWs l) then perLine
  else if (decodeShare name text').toBool then [(name, text')]
  else if perLine.any fun (label, l) => (decodeShare label l).toBool then perLine
  else [(name, text')]

/-- Cut the bytes into chunks of `size` bytes (the last one may be shorter). -/
def chunksOf (bs : ByteArray) (size : Nat) : List ByteArray :=
  (List.range ((bs.size + size - 1) / size)).map fun i => bs.extract (i * size) ((i + 1) * size)

/-- `cutLines` (what the executable does with stdin and large files, chunk by chunk) gives the
lines `stdinShares` gives for the whole text, for chunks of 1, 2, 3, 5 and 64 bytes and for
the text as one chunk. -/
def cutAgrees (t : String) : Bool :=
  let want := (stdinShares t).map fun (label, l) => (label, l.toUTF8)
  [1, 2, 3, 5, 64, t.utf8ByteSize + 1].all fun size =>
    (cutLines (chunksOf t.toUTF8 size)).map (fun (n, l) => (s!"stdin line {n}", l)) == want

/-- Run `decodePacked` (what the executable calls) and `decodeShare` (what the theorems are
about) on the same text. `true` if they give the same record or the same error, and it is a
record exactly when `wantOk`. (`decodePacked_eq` proves they always agree; this checks the
compiled code.) -/
def fastDecodeAgrees (s : String) (wantOk : Bool := true) : Bool :=
  match decodePacked "l" s, decodeShare "l" s with
  | .ok p, .ok r => wantOk && p.setId == r.setId && p.k == r.k && p.x == r.share.x &&
      p.fmt == r.fmt && p.token == r.token && p.ys == r.share.ys
  | .error a, .error b => !wantOk && a == b
  | _, _ => false

/-- The same kind of split of "abc", written as words. -/
def wordsA : List String := sharesOf .words 2 3 "abc".toUTF8.toList 1

/-- Shares of another 2-of-3 split of "abc". -/
def sharesB : List String :=
  match makeShares 2 3 "abc".toUTF8.toList (randBytes 2 (randomBytesNeeded 2 3)).1 [5, 6, 7, 8] with
  | .ok s => s | .error _ => []

/-- The forgery from [README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares). The holder of hex share `s`
(index `x₁`) wants `combine` with the
share at index `x₂` to return `secret ⊕ ds`. Reconstruction is linear (changing share `x₁` by
`δ` changes the result by `λ·δ`, `λ = x₂ / (x₁ + x₂)`) and CRC-32 is affine, so they can fix up
the secret tag too, then re-encode the share with a correct checksum. They never see the
secret. On a `qs2` or `qs3` share the AMD tag cannot be fixed up this way (the forger does not
know the key), so only the secret bytes are changed; a `qs3` token is left as it is. -/
def forge (s : String) (x2 : GF256) (ds : List UInt8) : String :=
  match Encoding.decode s with
  | .error _ => s
  | .ok r =>
    let delta := match r.fmt with
      | .v1 =>
        let len := r.share.ys.length - 4
        (ds ++ Crc32.toBytes (Crc32.crc32 ds ^^^ Crc32.crc32 (List.replicate len 0))).map GF256.mk
      | .v2 | .v3 => (ds ++ List.replicate (r.share.ys.length - ds.length) 0).map GF256.mk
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

/-- A 2-of-4 split of "send 100 to bob" (`qs3`). -/
def sharesC : List String := sharesOf .hex 2 4 "send 100 to bob".toUTF8.toList 33

/-- The same secret split into `qs2` shares. -/
def sharesC2 : List String := sharesOf .hex 2 4 "send 100 to bob".toUTF8.toList 33 .v2

/-- The same secret split into old `qs1` shares. -/
def sharesC1 : List String := sharesOf .hex 2 4 "send 100 to bob".toUTF8.toList 33 .v1

/-- The change that turns "100" into "900". -/
def d900 : List UInt8 := (List.replicate 15 0).set 5 (('1'.toNat ^^^ '9'.toNat).toUInt8)

/-- Share 1 of `sharesC`, forged to turn "100" into "900" when combined with share 2. -/
def forgedC : String := forge sharesC[0]! ⟨2⟩ d900

/-- The same forgery on the `qs1` shares. -/
def forgedC1 : String := forge sharesC1[0]! ⟨2⟩ d900

/-- The same forgery on the `qs2` shares. -/
def forgedC2 : String := forge sharesC2[0]! ⟨2⟩ d900

/-- The cancel attack (README, "Forged shares"; `scripts/cancel-attack.py`). The forgers hold the
`k − 1` hex shares `mine` of a split and a split `own` of their own secret (same length and
threshold). For the honest indices `honest` (two or more), they pick an index `z` where the
honest shares' dependence on the dealer's bytes cancels, and a payload so that combining the
honest shares with theirs rebuilds `own`'s bytes `E*`. A `qs3` forged share gets the token of
`own`'s token polynomial at `z`; the honest tokens do not fit it. -/
def cancelAttack (mine own : List String) (honest : List GF256) : String := Id.run do
  let decodeAll := fun (l : List String) =>
    l.filterMap fun s => match Encoding.decode s with | .ok r => some r | .error _ => none
  let mine := decodeAll mine
  let own := decodeAll own
  let some r0 := mine.head? | return ""
  let k := r0.k.toNat
  let n := r0.share.ys.length
  let C := mine.map (·.share.x)
  let target := interpolateShares (own.map (·.share))
  -- `basis0 h`: the Lagrange basis of node 0 among `0 :: C`, at `h`.
  let basis0 := fun (h : GF256) =>
    (interpolateSharesAt h (⟨0, [1]⟩ :: C.map fun c => ⟨c, [0]⟩)).headD 0
  let weightOf := fun (Z : List GF256) (z : GF256) =>
    (interpolateShares (Z.map fun x => ⟨x, [if x == z then 1 else 0]⟩)).headD 0
  let candidates := (List.range 255).map fun i => (⟨(i + 1).toUInt8⟩ : GF256)
  let some z := candidates.find? fun z =>
      !(honest.contains z || C.contains z) &&
      (honest.foldl (fun a h => a + weightOf (honest ++ [z]) h * basis0 h) 0) == 0
    | return ""
  let Z := honest ++ [z]
  let zeros : Shamir.Share := ⟨0, List.replicate n 0⟩
  let known := interpolateShares (Z.map fun x =>
    if x == z then ⟨z, List.replicate n 0⟩
    else ⟨x, interpolateSharesAt x (zeros :: mine.map (·.share))⟩)
  let wz := weightOf Z z
  let y := List.zipWith (fun e c => (e + c) * GF256.inv wz) target known
  let token := match r0.fmt with
    | .v3 =>
      let L := n - 32 - 16 * k
      ByteCoords.toBytes (Token.tokenAt (Token.coeffsOf k ((target.drop L).take (16 * k))) z)
    | _ => []
  return encodeRecord .hex { r0 with share := ⟨z, y⟩, token := token }

/-- A 3-of-5 split of "the real secret!" and the forgers' own 3-of-3 split of "attacker chosen!",
in format `fmt`. -/
def gapShares (fmt : Encoding.Fmt) : List String × List String :=
  (sharesOf .hex 3 5 "the real secret!".toUTF8.toList 51 fmt,
   sharesOf .hex 3 3 "attacker chosen!".toUTF8.toList 52 fmt)

/-- The cancel attack on `gapShares fmt`: forgers hold shares 1 and 2, honest shares 3 and 4. -/
def cancelOn (fmt : Encoding.Fmt) : String :=
  let (target, own) := gapShares fmt
  cancelAttack (target.take 2) own [⟨3⟩, ⟨4⟩]

/-- Change one hex digit of the token field of a `qs3` hex share. -/
def damageToken (s : String) : String :=
  match s.splitOn "-" with
  | [a, b, c, d, e, tok, f] =>
    let tok' := String.ofList (tok.toList.set 3 (if tok.toList[3]? == some '0' then '1' else '0'))
    "-".intercalate [a, b, c, d, e, tok', f]
  | _ => s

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
    ⟨"args: combine with files", okEq (parseArgs ["combine", "a", "b"]) (.combine ["a", "b"] none)⟩,
    ⟨"args: split --help shows help", okEq (parseArgs ["split", "--help"]) .help⟩,
    ⟨"args: split -k 2 -h shows help", okEq (parseArgs ["split", "-k", "2", "-h"]) .help⟩,
    ⟨"args: combine --help shows help", okEq (parseArgs ["combine", "--help"]) .help⟩,
    ⟨"args: combine -o names the output file",
      okEq (parseArgs ["combine", "-o", "s.bin", "a"]) (.combine ["a"] (some "s.bin")) &&
        okEq (parseArgs ["combine", "a", "--out", "s.bin"]) (.combine ["a"] (some "s.bin"))⟩,
    ⟨"args: combine --out without a value, or twice, is an error",
      (parseArgs ["combine", "a", "--out"]).toBool == false &&
        (parseArgs ["combine", "-o", "x", "-o", "y"]).toBool == false⟩,
    ⟨"args: an unknown option is an error, not a file name",
      errContains (parseArgs ["combine", "--bogus", "a"]) "unknown option '--bogus' for combine" &&
        (parseArgs ["convert", "--hex", "-x"]).toBool == false &&
        (parseArgs ["verify", "--out", "x"]).toBool == false &&
        (parseArgs ["info", "--words"]).toBool == false⟩,
    ⟨"args: after -- every argument is a file name",
      okEq (parseArgs ["combine", "a", "--", "-b", "--out"]) (.combine ["a", "-b", "--out"] none)⟩,
    ⟨"args: a lone - is a file name", okEq (parseArgs ["combine", "-"]) (.combine ["-"] none)⟩,
    ⟨"args: verify and info take files",
      okEq (parseArgs ["verify", "a", "b"]) (.verify ["a", "b"]) &&
        okEq (parseArgs ["info"]) (.info []) && okEq (parseArgs ["info", "-h"]) .help⟩,
    ⟨"args: a repeated split option is an error",
      errContains (parseArgs ["split", "-k", "2", "--threshold", "3", "-n", "5"]) "given twice" &&
        (parseArgs ["split", "-k", "2", "-n", "5", "-n", "6"]).toBool == false &&
        (parseArgs ["split", "-k", "2", "-n", "5", "--in", "a", "--in", "b"]).toBool == false &&
        (parseArgs ["split", "-k", "2", "-n", "5", "--out-dir", "a", "--out-dir", "b"]).toBool
          == false⟩,
    ⟨"args: a count is decimal digits only",
      (parseArgs ["split", "-k", "1_0", "-n", "20"]).toBool == false &&
        (parseArgs ["split", "-k", "", "-n", "20"]).toBool == false &&
        (parseArgs ["split", "-k", "+2", "-n", "20"]).toBool == false &&
        okEq (parseArgs ["split", "-k", "02", "-n", "003"]) (.split 2 3 none none .hex)⟩,
    ⟨"args: threshold and share count out of range are bad usage",
      errContains (parseArgs ["split", "-k", "1", "-n", "3"]) "2 ≤ threshold ≤ shares ≤ 255" &&
        (parseArgs ["split", "-k", "4", "-n", "3"]).toBool == false &&
        (parseArgs ["split", "-k", "2", "-n", "256"]).toBool == false &&
        okEq (parseArgs ["split", "-k", "255", "-n", "255"]) (.split 255 255 none none .hex)⟩,
    ⟨"fast split path = makeShares: qs3, qs2, qs1, hex",
      fastAgrees 2 3 "abc".toUTF8.toList 11 .hex .v3 && fastAgrees 3 5 (randBytes 5 40).1 12 .hex .v2 &&
        fastAgrees 4 4 (randBytes 6 33).1 13 .hex .v1 && fastAgrees 7 9 [0] 14 .hex .v3⟩,
    ⟨"fast split path = makeShares: words",
      fastAgrees 2 3 (randBytes 7 20).1 15 .words .v3 && fastAgrees 3 4 (randBytes 8 100).1 16 .words .v2 &&
        fastAgrees 2 2 (randBytes 9 251).1 17 .words .v1⟩,
    ⟨"fast split path = makeShares: largest threshold and share count",
      fastAgrees 255 255 (randBytes 10 3).1 18 .hex .v3 && fastAgrees 2 255 (randBytes 11 17).1 19 .hex .v3⟩,
    ⟨"fast split path = makeShares: more random bytes than needed",
      fastAgrees 3 5 (randBytes 12 50).1 20 .hex .v3 true 1000 &&
        fastAgrees 3 5 (randBytes 12 50).1 20 .hex .v1 true 7⟩,
    ⟨"fast split path = makeShares: the same errors",
      fastAgrees 3 5 (randBytes 13 50).1 21 .hex .v3 false 0 1 &&
        fastAgrees 3 5 (randBytes 13 50).1 21 .hex .v2 false 0 60 &&
        fastAgrees 3 5 [] 22 .hex .v3 false && fastAgrees 1 5 [1, 2] 23 .hex .v3 false &&
        fastAgrees 5 4 [1, 2] 24 .hex .v3 false && fastAgrees 2 256 [1, 2] 25 .hex .v3 false &&
        fastAgrees 2 3 (randBytes 14 200).1 26 .words .v3 false &&
        fastAgrees 14 20 [1] 27 .words .v3 false⟩,
    ⟨"fast share reader = decodeShare: hex shares of every format, with whitespace around",
      (sharesA ++ sharesC ++ sharesC1 ++ sharesC2 ++ sharesOf .hex 5 9 (randBytes 31 300).1 32).all
          (fastDecodeAgrees ·) &&
        fastDecodeAgrees (sharesA[0]! ++ "\n") && fastDecodeAgrees (sharesA[0]! ++ " \t\r\n") &&
        fastDecodeAgrees ("  " ++ sharesA[1]!) && fastDecodeAgrees ("\n" ++ sharesC[2]! ++ "\n") &&
        fastDecodeAgrees (sharesC[0]!.map Char.toUpper |>.replace "QS3" "qs3")⟩,
    ⟨"fast share reader = decodeShare: word shares",
      wordsA.all (fastDecodeAgrees ·) && fastDecodeAgrees (" " ++ wordsA[0]! ++ "\n")⟩,
    ⟨"fast share reader = decodeShare: the same errors",
      (["", " ", "-", "qs3-", "qs3", "qs9-00000000-02-01-00-00000000", "hello world",
        sharesA[0]! ++ "x", sharesA[0]! ++ " x", sharesA[0]! ++ "\u00a0", "é" ++ sharesA[0]!,
        sharesA[0]! ++ "-00", (sharesA[0]!.take 30).toString, damage sharesA[1]! 30,
        damage sharesA[1]! 2, damage sharesA[1]! 5, damageToken sharesC[0]!,
        sharesA[0]!.replace "qs3" "qs2", sharesC1[0]!.replace "qs1" "qs3",
        sharesA[0]! ++ "\n" ++ sharesA[1]!, wordsA[0]! ++ " zzzz", sharesA[0]!.replace "-" " ",
        damage sharesA[0]! (sharesA[0]!.length - 1), " \t" ++ damage sharesC[1]! 25 ++ "\r\n",
        "\n" ++ damage sharesC1[0]! 21, damage sharesC2[0]! 22 ++ " "] :
          List String).all (fastDecodeAgrees · false)⟩,
    ⟨"reader = decodeShare on long texts: well-formed, upper case, padded",
      [Encoding.Fmt.v1, .v2, .v3].all fun fmt =>
        let s := (bigShares fmt)[0]!
        let up := "qs" ++ ((s.drop 2).toString.map Char.toUpper)
        readerAgrees s && readerAgrees up && readerAgrees (" \t" ++ up ++ "\r\n") &&
          readerAgrees (setChar s 9000 'A') && readerAgrees (s.map Char.toUpper)⟩,
    ⟨"reader = decodeShare on long texts: the same errors",
      let s := (bigShares .v3)[1]!
      let n := s.length
      ([(s.take 20000).toString, (s.take 20001).toString, (s.drop 1).toString,
        (s.drop 30).toString, setChar s 9000 'z', setChar s 9000 ' ', setChar s 9000 '-',
        setChar s 9000 'é', setChar s 2 '4', setChar s 0 'x', setChar s 3 'a', setChar s 5 'g',
        setChar s 12 'a', setChar s 13 '-', setChar s (n - 9) 'a', setChar s (n - 3) 'q',
        setChar s (n - 42) '0', setChar s (n - 20) 'g', s ++ "-00", s ++ "-", "-" ++ s,
        s.replace "-" "", s.replace "-" " ", s.replace "qs3" "qs1", s.replace "qs3" "qs2",
        (bigShares .v1)[0]!.replace "qs1" "qs3", (bigShares .v2)[0]!.replace "qs2" "qs1",
        s ++ s, s ++ "-" ++ s, s ++ "\n" ++ s, s ++ " x", "x " ++ s, s ++ "\u00a0",
        (s.take 20000).toString ++ (s.drop 20001).toString, "qs3-" ++ (s.drop 30).toString,
        String.ofList (List.replicate 20000 ' '), String.ofList (List.replicate 20000 'a'),
        String.ofList (List.replicate 20000 '-'), " " ++ String.ofList (List.replicate 20000 '-'),
        String.ofList (List.replicate 20000 'a') ++ "-" ++ String.ofList (List.replicate 20000 'b'),
        "qs3-" ++ String.ofList (List.replicate 20000 'a'), wordsA[0]! ++
        String.ofList (List.replicate 20000 ' '), String.ofList (List.replicate 9000 'a') ++ " " ++
        String.ofList (List.replicate 9000 'b')] : List String).all readerAgrees⟩,
    ⟨"reader = decodeShare on long texts: several long fields",
      [Encoding.Fmt.v1, .v2, .v3].all fun fmt =>
        let s := (bigShares fmt)[0]!
        let f := s.splitOn "-"
        let pl := f[4]!
        let put := fun (i : Nat) (v : String) => "-".intercalate (f.set i v)
        (List.range f.length).all (fun i =>
          readerAgrees (put i pl) && readerAgrees (put i (pl.take 40).toString) &&
            readerAgrees (put i (pl.take 33).toString) && readerAgrees (put i "") &&
            readerAgrees ("-".intercalate ((f.set i pl).set 4 "00"))) &&
          readerAgrees ("-".intercalate (f ++ [pl])) &&
          readerAgrees ("-".intercalate (f.take 5 ++ [pl, pl] ++ f.drop 5)) &&
          readerAgrees ("-".intercalate (f.take 4 ++ f.drop 5)) &&
          readerAgrees ("-".intercalate (List.replicate 7 pl)) &&
          readerAgrees ("-".intercalate (List.replicate 6 pl))⟩,
    ⟨"reader = decodeShare on long texts: characters that are not ASCII",
      let s := (bigShares .v3)[1]!
      let n := s.length
      let sp := String.ofList (List.replicate 20000 ' ')
      let as := fun (k : Nat) => String.ofList (List.replicate k 'a')
      ([setChar s 0 'é', setChar s 2 '€', setChar s 5 'é', setChar s 13 '😀', setChar s 9000 '€',
        setChar s (n - 3) 'é', setChar s (n - 40) 'é', s ++ "é", "é" ++ s, s.replace "-" "é",
        s.replace "a" "é", s.replace "-" "-é", setChar (setChar s 9000 ' ') 9001 'é',
        sp ++ setChar s 9000 'é' ++ sp, "\u00a0" ++ s, s ++ s ++ s ++ s ++ "é",
        sp ++ "héllo" ++ sp, "héllo" ++ sp ++ "wörld", sp ++ wordsA[0]! ++ " é", "é" ++ sp,
        sp ++ "é", String.ofList (List.replicate 20000 'é'),
        String.ofList (List.replicate 9000 '€') ++ "-", "é" ++ as 8191 ++ sp,
        "é" ++ as 8192 ++ sp, "é-" ++ as 8190 ++ sp, "é " ++ as 8190 ++ sp ++ "😀",
        String.ofList (List.replicate 5000 '😀') ++ sp,
        "é" ++ wordsA[0]! ++ sp, wordsA[0]! ++ sp ++ "é"] : List String).all readerAgrees⟩,
    ⟨"fast combine path = recoverSecret: hex, words, mixed, more than k shares, old formats",
      fastCombineAgrees [("a", sharesA[2]!), ("b", sharesA[0]!)] &&
        fastCombineAgrees [("a", wordsA[0]!), ("b", wordsA[1]!)] &&
        (match convertShares .words [("x", sharesA[1]!)] with
          | .ok [w] => fastCombineAgrees [("a", sharesA[0]!), ("b", w)]
          | _ => false) &&
        fastCombineAgrees (sharesC.map ("s", ·)) &&
        fastCombineAgrees [("a", sharesC1[0]!), ("b", sharesC1[1]!)] &&
        fastCombineAgrees [("a", sharesC2[2]!), ("b", sharesC2[0]!), ("c", sharesC2[1]!)] &&
        fastCombineAgrees ((sharesOf .hex 5 9 (randBytes 31 300).1 32).map ("s", ·))⟩,
    ⟨"fast combine path = recoverSecret: the same errors",
      fastCombineAgrees [] false &&
        fastCombineAgrees [("a", sharesA[0]!)] false &&
        fastCombineAgrees [("a", sharesA[0]!), ("b", "qs3-nonsense")] false &&
        fastCombineAgrees [("a", sharesA[0]!), ("b", sharesB[1]!)] false &&
        fastCombineAgrees [("a", wordsA[0]!), ("b", sharesA[1]!), ("c", wordsA[2]!)] false &&
        fastCombineAgrees [("a", sharesA[0]!), ("b", sharesA[0]!)] false &&
        fastCombineAgrees [("a", sharesA[0]!), ("b", damage sharesA[1]! 30)] false &&
        fastCombineAgrees [("a", sharesC[0]!), ("b", sharesC1[1]!)] false &&
        fastCombineAgrees [("f", forgedC), ("b", sharesC[1]!)] false &&
        fastCombineAgrees [("c", cancelOn .v3), ("h4", (gapShares .v3).1[3]!),
          ("h3", (gapShares .v3).1[2]!)] false⟩,
    ⟨"fast combine path = recoverSecret: forged share refused, and named with k + 2 shares",
      fastCombineAgrees [("f", forgedC), ("b", sharesC[1]!), ("c", sharesC[2]!)] false &&
        fastCombineAgrees [("b", sharesC[1]!), ("forged.txt", forgedC), ("c", sharesC[2]!),
          ("d", sharesC[3]!)] false &&
        errContains (recoverSecretBytes [("b", sharesC[1]!), ("forged.txt", forgedC),
          ("c", sharesC[2]!), ("d", sharesC[3]!)]) "forged.txt is the odd one out"⟩,
    ⟨"fast combine path = recoverSecret: old formats with a damaged or forged share",
      ([Encoding.Fmt.v1, Encoding.Fmt.v2].all fun fmt =>
        let inputs := [("c", cancelOn fmt), ("h4", (gapShares fmt).1[3]!),
          ("h3", (gapShares fmt).1[2]!)]
        fastCombineAgrees inputs true || fastCombineAgrees inputs false) &&
        fastCombineAgrees [("a", sharesC1[0]!), ("b", sharesC2[1]!)] false &&
        fastCombineAgrees [("a", sharesC1[0]!)] false &&
        fastCombineAgrees [("f", forgedC2), ("b", sharesC2[1]!)] false &&
        (fastCombineAgrees [("f", forgedC1), ("b", sharesC1[1]!)] true ||
          fastCombineAgrees [("f", forgedC1), ("b", sharesC1[1]!)] false) &&
        fastCombineAgrees [("f", forgedC1), ("b", sharesC1[1]!), ("c", sharesC1[2]!)] false⟩,
    ⟨"fast info and convert = describeShares and convertShares",
      fastInfoAgrees [("a", sharesA[0]!), ("w", wordsA[2]!)] &&
        fastInfoAgrees [("a", sharesC1[1]!)] && fastInfoAgrees [("a", sharesC2[1]!)] &&
        fastInfoAgrees (sharesC.map ("s", ·)) &&
        fastInfoAgrees [("a", sharesA[0]!), ("b", sharesA[0]!)] &&
        fastInfoAgrees [("a", " " ++ sharesA[0]! ++ "\n"), ("b", sharesB[1]!)] &&
        fastInfoAgrees [("bad", damage sharesA[0]! 30), ("b", sharesA[1]!)] &&
        fastInfoAgrees [("bad", "hello"), ("b", "qs3-nonsense"), ("c", "")] &&
        fastInfoAgrees [] &&
        fastInfoAgrees ((sharesOf .hex 2 3 (randBytes 77 300).1 78).map ("big", ·)) &&
        fastInfoAgrees ((sharesOf .words 3 4 (randBytes 79 40).1 80).map ("w", ·))⟩,
    ⟨"input: looksHexFast and isBlank agree with the list versions",
      (["", " ", "\t\r\n ", "-", " - ", "a-b", " a-b\r", "a -b", "a- b", "ab", " ab ", "a b",
        "é-é", " é-é\t", "é é-", "-\u00a0", "\u2028-", "a-b\n", "\r\na-b", "--", "- -", "a\tb-",
        sharesA[0]!, sharesA[0]! ++ "\r", "  " ++ sharesA[1]! ++ " \n", wordsA[0]!,
        sharesA[0]! ++ " " ++ sharesA[1]!] : List String).all fun l =>
        looksHexFast l.toUTF8 l.isValidUTF8 == looksHex (trimWs l) &&
          isBlank l == (trimWs l).isEmpty⟩,
    ⟨"input: cutting by byte ranges gives the same shares as cutting the text at line feeds",
      (["", "\n", "\n\n", " ", "a", "a\n", "\na", "a\nb", "a\r\nb\r\n", "\n\n a \n\n b\n \n",
        "\uFEFF", "\uFEFFa\nb", "\uFEFF\n", "a\uFEFFb\nc", "é\nü-\n", "x-y\nz-w", "x-y\n\nz w",
        sharesA[0]!, sharesA[0]! ++ "\n", String.intercalate "\n" sharesA,
        String.intercalate "\r\n" sharesA ++ "\r\n", "\uFEFF" ++ String.intercalate "\n\n" sharesA,
        wordsA[0]!, wordsA[0]!.replace " " "\n", String.intercalate "\n" wordsA,
        sharesA[1]! ++ "\n" ++ wordsA[0]!, sharesA[1]! ++ "\nhello\n", "hello\nworld\n",
        wordsA[0]!.replace " " "\n" ++ "\n\n" ++ sharesA[0]!] : List String).all fun t =>
        stdinShares t == stdinSharesRef t && fileShares "f" t == fileSharesRef "f" t⟩,
    ⟨"input: cutting a stream chunk by chunk gives the same lines",
      (["", "\n", "\n\n", " ", "a", "a\n", "\na", "a\nb", "a\r\nb\r\n", "\n\n a \n\n b\n \n",
        "\uFEFF", "\uFEFFa\nb", "\uFEFF\n", "\uFEFF\na", "a\uFEFFb\nc", "\n\uFEFFa", "é\nü-\n",
        "x-y\nz-w", "x-y\n\nz w", sharesA[0]!, sharesA[0]! ++ "\n", String.intercalate "\n" sharesA,
        String.intercalate "\r\n" sharesA ++ "\r\n", "\uFEFF" ++ String.intercalate "\n\n" sharesA,
        String.intercalate "\n" wordsA, " \t\n" ++ sharesA[1]! ++ "\n \n" ++ wordsA[0]!] :
          List String).all cutAgrees &&
        looksHexFast sharesA[0]!.toUTF8 sharesA[0]!.isValidUTF8 &&
        !looksHexFast wordsA[0]!.toUTF8 wordsA[0]!.isValidUTF8⟩,
    ⟨"input: a file with one hex share is one share",
      fileShares "f" (sharesA[0]! ++ "\n") == [("f", sharesA[0]! ++ "\n")]⟩,
    ⟨"input: a file with several hex shares has one per line",
      let inputs := fileShares "f" (String.intercalate "\n" sharesA ++ "\n")
      inputs.map (·.1) == ["f line 1", "f line 2", "f line 3"] &&
        okEq (recoverSecret inputs) "abc".toUTF8.toList⟩,
    ⟨"input: blank lines and Windows line ends are ignored",
      okEq (recoverSecret (fileShares "f" ("\r\n" ++ sharesA[2]! ++ "\r\n\r\n" ++ sharesA[0]! ++
        "\r\n"))) "abc".toUTF8.toList &&
        okEq (recoverSecret (stdinShares (sharesA[2]! ++ "\r\n \n" ++ sharesA[0]! ++ "\r\n")))
          "abc".toUTF8.toList⟩,
    ⟨"input: stdin lines are numbered as typed (blank lines count)",
      (stdinShares ("\n" ++ sharesA[0]! ++ "\n\n" ++ sharesA[1]!)).map (·.1)
        == ["stdin line 2", "stdin line 4"]⟩,
    ⟨"input: a byte-order mark is ignored (stdin and files)",
      okEq (recoverSecret (stdinShares ("﻿" ++ sharesA[0]! ++ "\n" ++ sharesA[1]!)))
        "abc".toUTF8.toList &&
        okEq (recoverSecret (fileShares "a" ("﻿" ++ sharesA[0]!) ++
          fileShares "b" ("﻿" ++ sharesA[1]! ++ "\n"))) "abc".toUTF8.toList⟩,
    ⟨"input: a word share wrapped over several lines is one share",
      let wrapped := String.intercalate "\n" (wordsA[0]!.splitOn " ")
      (fileShares "w" wrapped).length == 1 &&
        okEq (recoverSecret (fileShares "w" wrapped ++ fileShares "v" wordsA[1]!))
          "abc".toUTF8.toList⟩,
    ⟨"input: a file with several word shares has one per line",
      let inputs := fileShares "w" (String.intercalate "\n" wordsA)
      inputs.length == 3 && okEq (recoverSecret inputs) "abc".toUTF8.toList⟩,
    ⟨"input: hex and word shares, one per line in one file",
      okEq (recoverSecret (fileShares "m" (sharesA[1]! ++ "\n" ++
        (match convertShares .words [("a", sharesA[0]!)] with | .ok [w] => w | _ => "")))) 
        "abc".toUTF8.toList⟩,
    ⟨"input: a wrapped word share with a typo is reported as one share",
      let wrapped := String.intercalate "\n" ("zzzz" :: (wordsA[0]!.splitOn " ").drop 1)
      fileShares "w" wrapped == [("w", wrapped)] &&
        errContains (recoverSecret (fileShares "w" wrapped)) "w: word 1 is not in the word list"⟩,
    ⟨"input: in a file of shares, the bad line is named",
      errContains (recoverSecret (fileShares "f" (sharesA[0]! ++ "\n" ++ damage sharesA[1]! 30)))
        "f line 2: checksum mismatch"⟩,
    ⟨"verify: accepts what combine accepts, and reports only sizes",
      match verifyShares [("a", sharesC[0]!), ("b", sharesC[1]!), ("c", sharesC[3]!)] with
      | .ok msg => (msg.splitOn "3 shares fit together").length > 1 &&
          (msg.splitOn "secret of 15 bytes").length > 1 && (msg.splitOn "send").length == 1 &&
          (msg.splitOn "qs1").length == 1
      | .error _ => false⟩,
    ⟨"verify: refuses what combine refuses",
      errContains (verifyShares [("a", sharesC[0]!)]) "needs 2 shares" &&
        errContains (verifyShares [("f", forgedC), ("b", sharesC[1]!)]) "integrity check failed" &&
        errContains (verifyShares []) "no shares given"⟩,
    ⟨"verify: warns that exactly k qs1 shares only detect accidents",
      (match verifyShares [("a", sharesC1[0]!), ("b", sharesC1[1]!)] with
        | .ok msg => (msg.splitOn "qs1").length > 1 | .error _ => false) &&
      (match verifyShares [("a", sharesC1[0]!), ("b", sharesC1[1]!), ("c", sharesC1[2]!)] with
        | .ok msg => (msg.splitOn "qs1").length == 1 | .error _ => false)⟩,
    ⟨"info: describes hex and word shares",
      match describeShares [("a", sharesA[0]!), ("w", wordsA[2]!)] with
      | .ok ([a, w, _], true) =>
        a == "a: qs3 hex share, set 01020304, index 1, threshold 2, secret of 3 bytes" &&
          (w.splitOn "w: qs3 word share, set ").length > 1 &&
          (w.splitOn ", index 3, threshold 2, secret of 3 bytes").length > 1
      | _ => false⟩,
    ⟨"info: old formats and their secret length",
      match describeShares [("a", sharesC1[1]!)], describeShares [("a", sharesC2[1]!)] with
      | .ok ([a, s], true), .ok ([b, _], true) =>
        (a.splitOn "qs1 hex share").length > 1 && (a.splitOn "secret of 15 bytes").length > 1 &&
          (b.splitOn "qs2 hex share").length > 1 && (b.splitOn "secret of 15 bytes").length > 1 &&
          (s.splitOn "1 more needed").length > 1
      | _, _ => false⟩,
    ⟨"info: says when there are enough shares (a repeated share counts once)",
      (match describeShares [("a", sharesA[0]!), ("b", sharesA[0]!)] with
        | .ok (lines, true) =>
          (lines.getLast!.splitOn "1 share of set 01020304: 1 more needed").length > 1
        | _ => false) &&
      (match describeShares [("a", sharesA[0]!), ("b", sharesA[2]!)] with
        | .ok (lines, true) =>
          (lines.getLast!.splitOn "2 different shares of set 01020304: enough to rebuild").length > 1
        | _ => false)⟩,
    ⟨"info: shares of two splits are reported, not combined",
      match describeShares [("a", sharesA[0]!), ("b", sharesB[1]!)] with
      | .ok (lines, true) => (lines.getLast!.splitOn "not all from the same split").length > 1
      | _ => false⟩,
    ⟨"info: keeps going past an unreadable share, and says so",
      match describeShares [("bad", damage sharesA[0]! 30), ("b", sharesA[1]!)] with
      | .ok ([bad, b, _], false) => (bad.splitOn "bad: checksum mismatch").length > 1 &&
          (b.splitOn "index 2").length > 1
      | _ => false⟩,
    ⟨"info: no shares is an error", (describeShares []).toBool == false⟩,
    ⟨"info and verify: a one-byte secret is \"1 byte\"",
      let one := sharesOf .hex 2 2 [7] 5
      (match describeShares [("a", one[0]!)] with
        | .ok (a :: _, true) => (a.splitOn "secret of 1 byte").length > 1 &&
            (a.splitOn "1 bytes").length == 1
        | _ => false) &&
      (match verifyShares [("a", one[0]!), ("b", one[1]!)] with
        | .ok msg => (msg.splitOn "secret of 1 byte").length > 1 &&
            (msg.splitOn "1 bytes").length == 1
        | .error _ => false)⟩,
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
    ⟨"words: 3-of-5 round trip of a 175-byte secret (the limit for k = 3)",
      let secret := (randBytes 31 175).1
      let ws := sharesOf .words 3 5 secret 12
      okEq (recoverSecret [("a", ws[4]!), ("b", ws[0]!), ("c", ws[2]!)]) secret⟩,
    ⟨"words: limits are 223 - 16k bytes",
      maxWordsSecretBytes 2 == 191 && maxWordsSecretBytes 3 == 175 &&
        maxWordsSecretBytes 13 == 15 && maxWordsSecretBytes 14 == 0 &&
        maxWordsSecretBytes 3 .v2 == 223⟩,
    ⟨"words: a 176-byte secret is refused for k = 3",
      errContains (makeShares 3 3 (List.replicate 176 1) (randBytes 1 1000).1 [0, 0, 0, 0] .words)
        "at most 175 bytes"⟩,
    ⟨"words: threshold 13 round trip of a 15-byte secret",
      let secret := (randBytes 35 15).1
      let ws := sharesOf .words 13 13 secret 18
      okEq (recoverSecret (ws.map ("w", ·))) secret⟩,
    ⟨"words: threshold 14 has no word shares",
      errContains (makeShares 14 14 [1] (randBytes 1 2000).1 [0, 0, 0, 0] .words)
        "not available for threshold 14"⟩,
    ⟨"words: old qs2 shares still hold 223 bytes",
      let secret := (randBytes 31 223).1
      let ws := sharesOf .words 3 5 secret 12 .v2
      okEq (recoverSecret [("a", ws[4]!), ("b", ws[0]!), ("c", ws[2]!)]) secret⟩,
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
      looksHex "qs1-00-11" && looksHex "qs2-00-11" && looksHex "qs3-00-11" && !looksHex "acid device wagon" &&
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
    ⟨"qs3: split writes qs3", sharesC.all (·.startsWith "qs3-")⟩,
    ⟨"qs3: genuine shares round trip",
      okEq (recoverSecret [("d", sharesC[3]!), ("b", sharesC[1]!)]) "send 100 to bob".toUTF8.toList⟩,
    ⟨"qs3: forgery with exactly k shares is refused",
      errContains (recoverSecret [("f", forgedC), ("b", sharesC[1]!)]) "forged"⟩,
    ⟨"qs3: forgery with exactly k shares, in either order, is refused",
      errContains (recoverSecret [("b", sharesC[1]!), ("f", forgedC)]) "integrity check failed"⟩,
    ⟨"qs3: a share with a changed index is refused with exactly k shares",
      ([5, 9, 77, 255] : List UInt8).all fun x =>
        errContains (recoverSecret [("r", relabel sharesC[0]! ⟨x⟩), ("b", sharesC[1]!)])
          "integrity check failed"⟩,
    ⟨"qs3: a changed token is refused (checksum fixed up)",
      let bad := match Encoding.decode sharesC[0]! with
        | .ok r => encodeRecord .hex { r with token := r.token.set 0 (r.token[0]! + 1) }
        | .error _ => ""
      errContains (recoverSecret [("t", bad), ("b", sharesC[1]!)]) "integrity check failed"⟩,
    ⟨"qs3: a changed token digit fails the checksum",
      errContains (recoverSecret [("t", damageToken sharesC[0]!), ("b", sharesC[1]!)]) "checksum"⟩,
    ⟨"qs2: the cancel attack still works (the gap closed by qs3)",
      let (target, _) := gapShares .v2
      okEq (recoverSecret [("h3", target[2]!), ("h4", target[3]!), ("c", cancelOn .v2)])
        "attacker chosen!".toUTF8.toList⟩,
    ⟨"qs3: the cancel attack is refused",
      let (target, _) := gapShares .v3
      errContains (recoverSecret [("h3", target[2]!), ("h4", target[3]!), ("c", cancelOn .v3)])
        "integrity check failed"⟩,
    ⟨"qs3: the cancel attack is refused in any order",
      let (target, _) := gapShares .v3
      errContains (recoverSecret [("c", cancelOn .v3), ("h4", target[3]!), ("h3", target[2]!)])
        "integrity check failed"⟩,
    ⟨"qs3: the cancel attack's share is not a qs3 share of the target",
      (cancelOn .v3).startsWith "qs3-" && (cancelOn .v3).length == (gapShares .v3).1[0]!.length⟩,
    ⟨"qs2: forgery with exactly k shares is refused (AMD tag)",
      errContains (recoverSecret [("f", forgedC2), ("b", sharesC2[1]!)]) "integrity check failed"⟩,
    ⟨"qs2: a share with a changed index is refused with exactly k shares",
      ([5, 9, 77, 255] : List UInt8).all fun x =>
        errContains (recoverSecret [("r", relabel sharesC2[0]! ⟨x⟩), ("b", sharesC2[1]!)])
          "integrity check failed"⟩,
    ⟨"qs2: genuine shares round trip",
      okEq (recoverSecret [("c", sharesC2[2]!), ("a", sharesC2[0]!)]) "send 100 to bob".toUTF8.toList⟩,
    ⟨"qs1: a share with a changed index is refused too (CRC tag, by chance 2^-32)",
      errContains (recoverSecret [("r", relabel sharesC1[0]! ⟨5⟩), ("b", sharesC1[1]!)])
        "integrity check failed"⟩,
    ⟨"qs1 and qs2 shares cannot be mixed (same set id, relabelled format)",
      let asQs2 := match Encoding.decode sharesC1[1]! with
        | .ok r => encodeRecord .hex { r with fmt := .v2 }
        | .error _ => ""
      errContains (recoverSecret [("a", sharesC1[0]!), ("b", asQs2)]) "mix formats"⟩,
    ⟨"qs2 and qs3 shares cannot be mixed (same set id, relabelled format)",
      let asQs3 := match Encoding.decode sharesC2[1]! with
        | .ok r => encodeRecord .hex { r with fmt := .v3, token := List.replicate 16 0 }
        | .error _ => ""
      errContains (recoverSecret [("a", sharesC2[0]!), ("b", asQs3)]) "mix formats"⟩,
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

/-! ## Frozen `qs3` vectors

The `qs3` format is frozen ([README: Format stability](https://github.com/KhaledSaeed18/qedshare#format-stability)):
every later version must read these shares, and must write exactly these strings from these
inputs. **Never change the strings below.** If one of these tests fails, the format changed: the
change needs a new format tag, not new vectors. -/

/-- The secret of the frozen vectors. -/
def frozenSecret : List UInt8 := "qs3 is frozen".toUTF8.toList

/-- The "random" bytes of the frozen vectors: byte `i` is `7i + 3 mod 256`. -/
def frozenRandom : List UInt8 :=
  (List.range (randomBytesNeeded 2 frozenSecret.length)).map fun i => (i * 7 + 3).toUInt8

/-- The set id bytes of the frozen vectors. -/
def frozenSetId : List UInt8 := [0x51, 0x45, 0x44, 0x33]

/-- `split -k 2 -n 3` of `frozenSecret`, as hex shares. -/
def frozenHex : List String := [
    "qs3-51454433-02-01-2229524806055de2f9fde3c5c9ddcf3d4b4547457b4d5f4d3bc5c7c5cbfdcfddcbc547455b4d7f4d5b4547c5cb8d9f8dbbb597958bfd8f9d8bb5b7959b167737a789a1dae561dfaed96cba1d80-90907070709090b0b09090f0f0f09090-35f25473",
    "qs3-51454433-02-02-d7c7f1f0b79fda757f50533e3b340be215002f36017c734a2dc3dcf5f2dfa0a99e8b849d8ab798e1e6d3cc5e59043b3245505f4651acc3fafd88979e990f782392a7c2a2943b9862049a51bd29-aeb578636a9a878c9df6eba0a9b25f44-d3f53fce",
    "qs3-51454433-02-03-849d9098d8e9a7f1f4c2ca9e9c9abe5ed6cafeeede9a9ebed6c1d5e5e5c18585adb1c5d5c5e1c5858da1b5dede8aaeaee6faeefeee6a0e2e266a7e6e6ef17d2f81bde38abb0da5264fc808dd4e-4d5f899b959c8a9886d4c2909e8c1a08-73cfc67d"]

/-- The same three shares, as word shares. -/
def frozenWords : List String := [
    "addict mechanic extra gravity cactus pledge master clean elite coral first shine panther vehicle blame desert song tumble spend model fish pluck large polar shift dilemma indicate wine worry tourist bench trim forget hip spy repair federal title comfort recycle misery tank grass climb save sick involve issue resource proud sheriff unveil kidney shadow manual frequent gift word rent sunny peace scare drastic asthma idea loyal category gesture animal embody sense bulk mountain magic device blind length",
    "addict mechanic extra gravity cage cheap gallery wreck vague rude walk turtle vital civil wedding grief armor awful divorce fury gas sail snake east sense tray lake satisfy appear soon come neck melt rubber debris soap devote connect goat manual crane clever blind million bracket giggle typical rain nurse visit duck utility decrease fault appear family describe seek license cruise bridge network river pyramid gloom feel peanut bomb term into live curve gap carpet also near useless",
    "addict mechanic extra gravity cage plug bar rare occur shrug hazard token equip grab kidney nation salad wall razor worry unknown essence kit suspect scrub quality just loan flame strategy shove rival shine athlete gesture brave brave urge kick fiction puzzle daughter roof worry trade alpha review snap lazy inflict rough where way ten mixed first asset circle negative mosquito miss poet cube van oppose provide cargo country hood genuine draw spice borrow elephant paper puppy parade"]

/-- The frozen-format tests: what is written, and what is read back. -/
def frozenCases : List TestCase :=
  [ ⟨"frozen qs3: split writes exactly the frozen hex shares",
      okEq (makeShares 2 3 frozenSecret frozenRandom frozenSetId .hex) frozenHex⟩,
    ⟨"frozen qs3: split --words writes exactly the frozen word shares",
      okEq (makeShares 2 3 frozenSecret frozenRandom frozenSetId .words) frozenWords⟩,
    ⟨"frozen qs3: the executable's split path writes the same",
      okEq (makeSharesBytes 2 3 frozenSecret
        (ByteArray.mk frozenRandom.toArray) frozenSetId .hex) frozenHex⟩,
    ⟨"frozen qs3: hex converts to the frozen words and back",
      okEq (convertShares .words (frozenHex.map fun s => ("h", s))) frozenWords &&
      okEq (convertShares .hex (frozenWords.map fun s => ("w", s))) frozenHex⟩ ] ++
  ([(0, 1), (2, 0), (1, 2)].flatMap fun (i, j) =>
    [ ⟨s!"frozen qs3: hex shares {i + 1} and {j + 1} give the secret",
        okEq (recoverSecret [("a", frozenHex[i]!), ("b", frozenHex[j]!)]) frozenSecret⟩,
      ⟨s!"frozen qs3: word shares {i + 1} and {j + 1} give the secret",
        okEq (recoverSecret [("a", frozenWords[i]!), ("b", frozenWords[j]!)]) frozenSecret⟩,
      ⟨s!"frozen qs3: hex share {i + 1} and word share {j + 1} give the secret",
        okEq (recoverSecret [("a", frozenHex[i]!), ("b", frozenWords[j]!)]) frozenSecret⟩,
      ⟨s!"frozen qs3: the executable's combine path reads shares {i + 1} and {j + 1}",
        okEq (recoverSecretBytes [("a", frozenHex[i]!), ("b", frozenWords[j]!)])
          (ByteArray.mk frozenSecret.toArray)⟩ ]) ++
  [ ⟨"frozen qs3: all three shares give the secret",
      okEq (recoverSecret (frozenHex.map fun s => ("s", s))) frozenSecret⟩ ]

/-- Run all CLI tests and return the number of failures. -/
def run : IO Nat := runTests "cli" (cases ++ frozenCases)

end QedShare.Tests.Cli
