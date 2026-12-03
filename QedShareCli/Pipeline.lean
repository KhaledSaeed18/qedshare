import QedShare

/-!
# Pure CLI pipeline

The glue between bytes and share strings, with **no IO**, so the whole CLI flow can be tested
deterministically. `QedShareCli.Main` only reads input, fetches OS randomness, and writes output.

* `makeShares`: secret bytes + random bytes → share strings (`qs1-…`)
* `recoverSecret`: share strings → secret bytes

Error messages never contain secret bytes or share payloads.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- The largest secret the CLI accepts: 1 MiB. Shamir sharing is meant for keys and passwords;
to protect a large file, encrypt it and split the key. (The core works on lists, so much larger
inputs would use a lot of memory.) -/
def maxSecretBytes : Nat := 1024 * 1024

/-- Longest share string `recoverSecret` accepts: the encoding of a share of a
`maxSecretBytes` secret (`qs1`, 5 dashes, set id, `k`, `x`, checksum, and the payload of
`secret ‖ tag`, all hex). -/
def maxShareChars : Nat := 3 + 5 + 8 + 2 + 2 + 8 + 2 * (maxSecretBytes + 4)

/-- Number of random bytes `makeShares` needs: `k − 1` coefficients per byte of `secret ‖ tag`. -/
def randomBytesNeeded (k secretLen : Nat) : Nat := (secretLen + 4) * (k - 1)

/-- Cut `bytes` into `len` coefficient lists of `k − 1` field elements each (chunk `b` is
`bytes[b·(k−1) … (b+1)·(k−1))`). Slicing an `Array` keeps this linear in the secret length. -/
def chunkRandomness (k len : Nat) (bytes : List UInt8) : List Poly :=
  let arr := bytes.toArray
  (List.range len).map fun b =>
    (arr.extract (b * (k - 1)) ((b + 1) * (k - 1))).toList.map GF256.mk

/-- Read 4 bytes as a big-endian `UInt32` (or `0` if there are fewer than 4). -/
def setIdOf (bytes : List UInt8) : UInt32 := (Encoding.fromBytes4 (bytes.take 4)).getD 0

/-- Split `secret` into share strings with threshold `k` and `n` shares, using `random`
(at least `randomBytesNeeded k secret.length` bytes) and `setIdBytes` (4 bytes). -/
def makeShares (k n : Nat) (secret : List UInt8) (random : List UInt8) (setIdBytes : List UInt8) :
    Except String (List String) := do
  let some p := Params.mk? k n
    | throw s!"invalid parameters: need 2 ≤ threshold ≤ shares ≤ 255 (got threshold {k}, shares {n})"
  if secret.isEmpty then throw "the secret is empty"
  if secret.length > maxSecretBytes then
    throw s!"the secret is too large ({secret.length} bytes; the limit is 1 MiB). \
      Shamir sharing is meant for keys and passwords: encrypt the file and split its key instead"
  let tagged := (withTag secret).map GF256.mk
  if random.length < randomBytesNeeded k secret.length then
    throw "internal error: not enough random bytes"
  let rand := chunkRandomness k tagged.length random
  match split p tagged rand with
  | .error _ => throw "internal error: randomness has the wrong shape"
  | .ok shares =>
    let setId := setIdOf setIdBytes
    return shares.map fun sh => encode ⟨setId, k.toUInt8, sh⟩

/-- Remove leading and trailing whitespace. -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Why a set of share strings could not be turned back into the secret. -/
def describeDecodeError : DecodeError → String
  | .badLayout => "not a qedshare share (expected qs1-<setid>-<k>-<x>-<payload>-<checksum>)"
  | .unknownTag => "unknown share format (expected a share starting with qs1-)"
  | .badField => "a field is not valid hex or has the wrong length"
  | .badChecksum => "checksum mismatch: the share was mistyped or damaged"

/-- Describe a `combine` error. -/
def describeCombineError : CombineError → String
  | .tooFewShares => "not enough shares for this threshold"
  | .zeroIndex => "a share has index 0, which qedshare never produces"
  | .duplicateIndex => "the same share was given twice"
  | .lengthMismatch => "the shares have different lengths (they are not from the same split)"

/-- Rebuild the secret from labelled share strings (`label` names the file or line in errors). -/
def recoverSecret (inputs : List (String × String)) : Except String (List UInt8) := do
  if inputs.isEmpty then throw "no shares given"
  let records ← inputs.mapM fun (label, s) => do
    let s := trimWs s
    if s.length > maxShareChars then
      throw s!"{label}: too long to be a qedshare share (secrets are at most 1 MiB)"
    match decode s with
    | .ok r => pure r
    | .error e => throw s!"{label}: {describeDecodeError e}"
  let first := records.head!
  if !records.all (·.setId == first.setId) then
    throw "the shares come from different splits (set ids differ)"
  if !records.all (·.k == first.k) then
    throw "the shares disagree on the threshold"
  let k := first.k.toNat
  if records.length < k then
    throw s!"this secret needs {k} shares, but only {records.length} were given"
  match combine k (records.map (·.share)) with
  | .error e => throw (describeCombineError e)
  | .ok tagged =>
    match stripTag (tagged.map (·.val)) with
    | some secret => pure secret
    | none => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"

end QedShare.Cli
