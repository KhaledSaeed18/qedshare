import QedShare
import QedShareCli.Args

/-!
# Pure CLI pipeline

The glue between bytes and share strings, with **no IO**, so the whole CLI flow can be tested
deterministically. `QedShareCli.Main` only reads input, fetches OS randomness, and writes output.

* `makeShares`: secret bytes + random bytes → share strings (`qs2-…` hex or BIP-39 words)
* `recoverSecret`: share strings (hex, words, or a mix) → secret bytes
* `convertShares`: share strings → the same shares in the other form

Error messages never contain secret bytes or share payloads.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- The largest secret the CLI accepts: 1 MiB. Shamir sharing is meant for keys and passwords;
to protect a large file, encrypt it and split the key. (The core works on lists, so much larger
inputs would use a lot of memory.) -/
def maxSecretBytes : Nat := 1024 * 1024

/-- Bytes the secret tag adds: 4 for `qs1` (CRC-32), 32 for `qs2` (AMD key and tag). -/
def tagBytes : Fmt → Nat
  | .v1 => 4
  | .v2 => 32

/-- Longest share string `recoverSecret` accepts: the encoding of a share of a
`maxSecretBytes` secret (`qs2`, 5 dashes, set id, `k`, `x`, checksum, and the payload of
`secret ‖ tag`, all hex). -/
def maxShareChars : Nat := 3 + 5 + 8 + 2 + 2 + 8 + 2 * (maxSecretBytes + tagBytes .v2)

/-- The largest secret a word share can hold: its payload (`secret ‖ tag`) must fit the one-byte
length field, so 223 bytes for `qs2` (251 for `qs1`)
([README: Share format](https://github.com/KhaledSaeed18/qedshare#share-format)). -/
def maxWordsSecretBytes (fmt : Fmt := .v2) : Nat := 255 - tagBytes fmt

/-- Longest text accepted as a word share. The longest real one (255-byte payload) has
⌈8·267/11⌉ = 195 words of at most 8 letters; this leaves plenty of room for extra whitespace. -/
def maxWordShareChars : Nat := 8192

/-- Write a share record in the chosen form. -/
def encodeRecord : ShareForm → ShareRecord → String
  | .hex, r => encode r
  | .words, r => Mnemonic.encode r

/-- Number of random bytes `makeShares` needs: `k − 1` coefficients per byte of `secret ‖ tag`,
plus the 16-byte AMD key for `qs2`. -/
def randomBytesNeeded (k secretLen : Nat) (fmt : Fmt := .v2) : Nat :=
  match fmt with
  | .v1 => (secretLen + 4) * (k - 1)
  | .v2 => 16 + (secretLen + 32) * (k - 1)

/-- `secret ‖ tag` for the format, and the random bytes left for the coefficients. For `qs2`
the first 16 random bytes are the AMD key. -/
def tagSecret (fmt : Fmt) (secret random : List UInt8) : List GF256 × List UInt8 :=
  match fmt with
  | .v1 => ((withTag secret).map GF256.mk, random)
  | .v2 => (Amd.encode (secret.map GF256.mk) (ByteCoords.ofBytes ((random.take 16).map GF256.mk)),
      random.drop 16)

/-- Check and remove the secret tag: `some secret`, or `none` if the check fails. -/
def untagSecret (fmt : Fmt) (tagged : List GF256) : Option (List UInt8) :=
  match fmt with
  | .v1 => stripTag (tagged.map (·.val))
  | .v2 => (Amd.decode tagged).map (·.map (·.val))

/-- Cut `bytes` into `len` coefficient lists of `k − 1` field elements each (chunk `b` is
`bytes[b·(k−1) … (b+1)·(k−1))`). Slicing an `Array` keeps this linear in the secret length. -/
def chunkRandomness (k len : Nat) (bytes : List UInt8) : List Poly :=
  let arr := bytes.toArray
  (List.range len).map fun b =>
    (arr.extract (b * (k - 1)) ((b + 1) * (k - 1))).toList.map GF256.mk

/-- Read 4 bytes as a big-endian `UInt32` (or `0` if there are fewer than 4). -/
def setIdOf (bytes : List UInt8) : UInt32 := (Encoding.fromBytes4 (bytes.take 4)).getD 0

/-- Split `secret` into share strings with threshold `k` and `n` shares, using `random`
(at least `randomBytesNeeded k secret.length` bytes) and `setIdBytes` (4 bytes). The CLI always
writes `qs2`; `fmt := .v1` exists only so the tests can make old-format shares. -/
def makeShares (k n : Nat) (secret : List UInt8) (random : List UInt8) (setIdBytes : List UInt8)
    (form : ShareForm := .hex) (fmt : Fmt := .v2) : Except String (List String) := do
  let some p := Params.mk? k n
    | throw s!"invalid parameters: need 2 ≤ threshold ≤ shares ≤ 255 (got threshold {k}, shares {n})"
  if secret.isEmpty then throw "the secret is empty"
  if secret.length > maxSecretBytes then
    throw s!"the secret is too large ({secret.length} bytes; the limit is 1 MiB). \
      Shamir sharing is meant for keys and passwords: encrypt the file and split its key instead"
  if form == .words && secret.length > maxWordsSecretBytes fmt then
    throw s!"word shares hold secrets of at most {maxWordsSecretBytes fmt} bytes (this one is \
      {secret.length} bytes); split it without --words to get hex shares"
  if random.length < randomBytesNeeded k secret.length fmt then
    throw "internal error: not enough random bytes"
  let (tagged, coeffBytes) := tagSecret fmt secret random
  let rand := chunkRandomness k tagged.length coeffBytes
  match split p tagged rand with
  | .error _ => throw "internal error: randomness has the wrong shape"
  | .ok shares =>
    let setId := setIdOf setIdBytes
    return shares.map fun sh => encodeRecord form ⟨setId, k.toUInt8, sh, fmt⟩

/-- Remove leading and trailing whitespace. -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Why a set of share strings could not be turned back into the secret. -/
def describeDecodeError : DecodeError → String
  | .badLayout => "not a qedshare share (expected qs2-<setid>-<k>-<x>-<payload>-<checksum>)"
  | .unknownTag => "unknown share format (expected a share starting with qs2- or qs1-)"
  | .badField => "a field is not valid hex or has the wrong length"
  | .badChecksum => "checksum mismatch: the share was mistyped or damaged"

/-- Why a word share could not be read. Positions are shown counting from 1. -/
def describeWordsError : Mnemonic.DecodeError → String
  | .unknownWord pos => s!"word {pos + 1} is not in the word list (check its spelling)"
  | .badLength => "wrong number of words for a word share (a word missing or extra?)"
  | .badVersion => "unknown word-share version"
  | .notCanonical => "the words do not form a valid word share (a word mistyped or out of order?)"
  | .badChecksum => "checksum mismatch: a word was mistyped, changed or swapped"

/-- `true` for the hex form: a single token containing `-` (`qs2-…`, `qs1-…`). Anything else is read as
words. -/
def looksHex (s : String) : Bool :=
  s.toList.contains '-' && !s.toList.any Char.isWhitespace

/-- Read one share, hex or words (`label` names the file or line in errors). -/
def decodeShare (label : String) (s : String) : Except String ShareRecord := do
  let s := trimWs s
  if looksHex s then
    if s.length > maxShareChars then
      throw s!"{label}: too long to be a qedshare share (secrets are at most 1 MiB)"
    match decode s with
    | .ok r => pure r
    | .error e => throw s!"{label}: {describeDecodeError e}"
  else
    if s.length > maxWordShareChars then
      throw s!"{label}: too long to be a word share"
    match Mnemonic.decode s with
    | .ok r => pure r
    | .error e => throw s!"{label}: {describeWordsError e}"

/-- Describe a `combine` error. -/
def describeCombineError : CombineError → String
  | .tooFewShares => "not enough shares for this threshold"
  | .zeroIndex => "a share has index 0, which qedshare never produces"
  | .duplicateIndex => "the same share was given twice"
  | .lengthMismatch => "the shares have different lengths (they are not from the same split)"
  | .inconsistent =>
    "the shares do not all fit together: at least one of them is wrong or forged"

/-- Above this much work (shares² × payload bytes), `oddOneOut` is skipped: it runs `combine`
once per share, and is only a hint. -/
def maxOddOneOutWork : Nat := 64 * 1024 * 1024

/-- After `combine` found that the shares do not all fit together: if leaving out exactly one
share makes the rest fit (and pass the secret tag), return that share's label.

Only tried with `k + 2` or more shares, so the rest still has `k + 1` shares to check against.
If exactly one share is bad, this always finds it: without it, the `k + 1` or more genuine shares
fit (`combine_consistent_split`); without any other share, the bad one is still among `k` or more
genuine ones and is caught (`combine_detects_forgery`). With several bad shares it may find none,
or (if the cheaters work together and few genuine shares are given) point at the wrong one, so it
is reported as a hint, never as proof. -/
def oddOneOut (k : Nat) (fmt : Fmt) (labelled : List (String × ShareRecord)) : Option String :=
  let m := labelled.length
  let len := (labelled.head?.map (·.2.share.ys.length)).getD 0
  if m < k + 2 || m * m * len > maxOddOneOutWork then none
  else
    let fitsWithout (i : Nat) : Bool :=
      match combine k ((labelled.eraseIdx i).map (·.2.share)) with
      | .ok tagged => (untagSecret fmt tagged).isSome
      | .error _ => false
    match (List.range m).filter fitsWithout with
    | [i] => labelled[i]?.map (·.1)
    | _ => none

/-- Rebuild the secret from labelled share strings (`label` names the file or line in errors). -/
def recoverSecret (inputs : List (String × String)) : Except String (List UInt8) := do
  if inputs.isEmpty then throw "no shares given"
  let labelled ← inputs.mapM fun (label, s) => do pure (label, ← decodeShare label s)
  let records := labelled.map (·.2)
  let first := records.head!
  if !records.all (·.setId == first.setId) then
    throw "the shares come from different splits (set ids differ)"
  if !records.all (·.k == first.k) then
    throw "the shares disagree on the threshold"
  if !records.all (·.fmt == first.fmt) then
    throw "the shares mix the qs1 and qs2 formats, so they are not from the same split"
  let k := first.k.toNat
  if records.length < k then
    throw s!"this secret needs {k} shares, but only {records.length} were given"
  match combine k (records.map (·.share)) with
  | .error .inconsistent =>
    match oddOneOut k first.fmt labelled with
    | some label =>
      throw s!"the shares do not all fit together: {label} is the odd one out (the other \
        {records.length - 1} agree with each other), so it is probably wrong or forged"
    | none => throw (describeCombineError .inconsistent)
  | .error e => throw (describeCombineError e)
  | .ok tagged =>
    match untagSecret first.fmt tagged with
    | some secret => pure secret
    | none =>
      match first.fmt with
      | .v1 => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"
      | .v2 => throw "integrity check failed: the shares do not fit together \
          (a wrong, damaged or forged share?)"

/-- Rewrite each share in the given form. Every share is fully checked (checksums included) on
the way; nothing is combined, so no secret is ever rebuilt. -/
def convertShares (form : ShareForm) (inputs : List (String × String)) :
    Except String (List String) := do
  if inputs.isEmpty then throw "no shares given"
  inputs.mapM fun (label, s) => do
    let r ← decodeShare label s
    if form == .words && r.share.ys.length > 255 then
      throw s!"{label}: this share is too long for words (its secret is over \
        {maxWordsSecretBytes r.fmt} bytes); keep it in hex"
    pure (encodeRecord form r)

end QedShare.Cli
