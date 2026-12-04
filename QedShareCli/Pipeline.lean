import QedShare
import QedShareCli.Args

/-!
# Pure CLI pipeline

The glue between bytes and share strings, with **no IO**, so the whole CLI flow can be tested
deterministically. `QedShareCli.Main` only reads input, fetches OS randomness, and writes output.

* `makeShares`: secret bytes + random bytes → share strings (`qs3-…` hex or BIP-39 words)
* `recoverSecret`: share strings (hex, words, or a mix) → secret bytes
* `convertShares`: share strings → the same shares in the other form
* `verifyShares`: share strings → "they rebuild a secret", without returning the secret
* `describeShares`: share strings → what each share says about itself (`info`)
* `stdinShares`, `fileShares` (and `stdinShareRanges`, `fileShareRanges`, which do not copy the
  shares out of the text): the text of stdin or of a file → labelled share strings

Error messages never contain secret bytes or share payloads.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- The largest secret the CLI accepts: 1 MiB. Shamir sharing is meant for keys and passwords;
to protect a large file, encrypt it and split the key. (The core works on lists, so much larger
inputs would use a lot of memory.) -/
def maxSecretBytes : Nat := 1024 * 1024

/-- Bytes the payload adds to the secret, for threshold `k`: 4 for `qs1` (CRC-32), 32 for `qs2`
(AMD key and tag), `32 + 16k` for `qs3` (also the `k` coefficients of the token polynomial). -/
def tagBytes (fmt : Fmt) (k : Nat) : Nat :=
  match fmt with
  | .v1 => 4
  | .v2 => 32
  | .v3 => 32 + 16 * k

/-- Longest share string `recoverSecret` accepts: the encoding of a share of a
`maxSecretBytes` secret (`qs3` with `k = 255`: 6 dashes, set id, `k`, `x`, token, checksum, and
the payload, all hex). -/
def maxShareChars : Nat := 3 + 6 + 8 + 2 + 2 + 32 + 8 + 2 * (maxSecretBytes + tagBytes .v3 255)

/-- The largest secret a word share can hold: its payload must fit the one-byte length field, so
`223 − 16k` bytes for `qs3` (`0` for `k ≥ 14`), 223 for `qs2` and 251 for `qs1`
([README: Share format](https://github.com/KhaledSaeed18/qedshare#share-format)). -/
def maxWordsSecretBytes (k : Nat) (fmt : Fmt := .v3) : Nat := 255 - tagBytes fmt k

/-- Longest text accepted as a word share. The longest real one (255-byte payload) has
⌈8·267/11⌉ = 195 words of at most 8 letters; this leaves plenty of room for extra whitespace. -/
def maxWordShareChars : Nat := 8192

/-- Write a share record in the chosen form. -/
def encodeRecord : ShareForm → ShareRecord → String
  | .hex, r => encode r
  | .words, r => Mnemonic.encode r

/-- Number of random bytes `makeShares` needs: `k − 1` coefficients per payload byte, plus the
16-byte AMD key (`qs2`, `qs3`) and the `16k` bytes of the token polynomial (`qs3`). -/
def randomBytesNeeded (k secretLen : Nat) (fmt : Fmt := .v3) : Nat :=
  match fmt with
  | .v1 => (secretLen + 4) * (k - 1)
  | .v2 => 16 + (secretLen + 32) * (k - 1)
  | .v3 => 16 + 16 * k + (secretLen + 32 + 16 * k) * (k - 1)

/-- The bytes to split for the format, the token polynomial (`qs3`; empty before), and the
random bytes left for the coefficients. The AMD key is the first 16 random bytes; for `qs3` the
next `16k` are the token polynomial. -/
def tagSecret (fmt : Fmt) (k : Nat) (secret random : List UInt8) :
    List GF256 × List GF2_128 × List UInt8 :=
  let key : GF2_128 := ByteCoords.ofBytes ((random.take 16).map GF256.mk)
  match fmt with
  | .v1 => ((withTag secret).map GF256.mk, [], random)
  | .v2 => (Amd.encode (secret.map GF256.mk) key, [], random.drop 16)
  | .v3 =>
    let G := Token.coeffsOf k (((random.drop 16).take (16 * k)).map GF256.mk)
    (Token.encode (secret.map GF256.mk) G key, G, random.drop (16 + 16 * k))

/-- Check and remove the secret tag (and, for `qs3`, the tokens of the shares used): `some
secret`, or `none` if a check fails. -/
def untagSecret (fmt : Fmt) (k : Nat) (tagged : List GF256) (toks : List (GF256 × List GF256)) :
    Option (List UInt8) :=
  match fmt with
  | .v1 => stripTag (tagged.map (·.val))
  | .v2 => (Amd.decode tagged).map (·.map (·.val))
  | .v3 => (Token.decode k tagged toks).map (·.map (·.val))

/-- The `(index, token)` pairs of some records. -/
def tokensOf (records : List ShareRecord) : List (GF256 × List GF256) :=
  records.map fun r => (r.share.x, r.token)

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
writes `qs3`; `fmt := .v1`/`.v2` exist only so the tests can make old-format shares. -/
def makeShares (k n : Nat) (secret : List UInt8) (random : List UInt8) (setIdBytes : List UInt8)
    (form : ShareForm := .hex) (fmt : Fmt := .v3) : Except String (List String) := do
  let some p := Params.mk? k n
    | throw s!"invalid parameters: need 2 ≤ threshold ≤ shares ≤ 255 (got threshold {k}, shares {n})"
  if secret.isEmpty then throw "the secret is empty"
  if secret.length > maxSecretBytes then
    throw s!"the secret is too large ({secret.length} bytes; the limit is 1 MiB). \
      Shamir sharing is meant for keys and passwords: encrypt the file and split its key instead"
  if form == .words && secret.length > maxWordsSecretBytes k fmt then
    if maxWordsSecretBytes k fmt == 0 then
      throw s!"word shares are not available for threshold {k} (at most 13): the share tokens \
        need 16 bytes per unit of threshold; split it without --words to get hex shares"
    else
      throw s!"with threshold {k}, word shares hold secrets of at most \
        {maxWordsSecretBytes k fmt} bytes (this one is {secret.length} bytes); split it without \
        --words to get hex shares"
  if random.length < randomBytesNeeded k secret.length fmt then
    throw "internal error: not enough random bytes"
  let (tagged, G, coeffBytes) := tagSecret fmt k secret random
  let rand := chunkRandomness k tagged.length coeffBytes
  match split p tagged rand with
  | .error _ => throw "internal error: randomness has the wrong shape"
  | .ok shares =>
    let setId := setIdOf setIdBytes
    return shares.map fun sh =>
      let token := match fmt with
        | .v3 => ByteCoords.toBytes (Token.tokenAt G sh.x)
        | _ => []
      encodeRecord form ⟨setId, k.toUInt8, sh, fmt, token⟩

/-- Remove leading and trailing whitespace. -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Why a set of share strings could not be turned back into the secret. -/
def describeDecodeError : DecodeError → String
  | .badLayout =>
    "not a qedshare share (expected qs3-<setid>-<k>-<x>-<payload>-<token>-<checksum>)"
  | .unknownTag => "unknown share format (expected a share starting with qs3-, qs2- or qs1-)"
  | .badField => "a field is not valid hex or has the wrong length"
  | .badChecksum => "checksum mismatch: the share was mistyped or damaged"

/-- Why a word share could not be read. Positions are shown counting from 1. -/
def describeWordsError : Mnemonic.DecodeError → String
  | .unknownWord pos => s!"word {pos + 1} is not in the word list (check its spelling)"
  | .badLength => "wrong number of words for a word share (a word missing or extra?)"
  | .badVersion => "unknown word-share version"
  | .notCanonical => "the words do not form a valid word share (a word mistyped or out of order?)"
  | .badChecksum => "checksum mismatch: a word was mistyped, changed or swapped"

/-- `true` for the hex form: a single run of text containing `-` (`qs3-…`, `qs2-…`, `qs1-…`).
Anything else is read as words. -/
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
      let rest := (labelled.eraseIdx i).map (·.2)
      match combine k (rest.map (·.share)) with
      | .ok tagged => (untagSecret fmt k tagged (tokensOf rest)).isSome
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
    throw "the shares mix formats (qs1, qs2, qs3), so they are not from the same split"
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
    match untagSecret first.fmt k tagged (tokensOf records) with
    | some secret => pure secret
    | none =>
      match first.fmt with
      | .v1 => throw "integrity check failed: the shares do not fit together (wrong or damaged share?)"
      | _ => throw "integrity check failed: the shares do not fit together \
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
        {maxWordsSecretBytes r.k.toNat r.fmt} bytes); keep it in hex"
    pure (encodeRecord form r)

/-! ## Checking and describing shares -/

/-- A byte count in words: `1 byte`, `5 bytes`. -/
def bytesText (n : Nat) : String := if n == 1 then "1 byte" else s!"{n} bytes"

/-- What `verify` prints for `count` shares that rebuild a secret of `secretLen` bytes: only
those two numbers, never the secret. `weak` adds the note for old `qs1` shares given without an
extra share. -/
def verifyMessage (count secretLen : Nat) (weak : Bool) : String :=
  let note := if weak then
      " (old qs1 shares: with exactly the threshold number of shares only accidental damage is \
        detected, not forgery)"
    else ""
  s!"ok: the {count} shares fit together and rebuild a secret of {bytesText secretLen}{note}"

/-- What `verify` prints for shares that rebuild a secret of `secretLen` bytes. -/
def verifyReport (inputs : List (String × String)) (secretLen : Nat) : String :=
  let weak : Bool := match inputs with
    | (label, s) :: _ =>
      match decodeShare label s with
      | .ok r => r.fmt == .v1 && inputs.length ≤ r.k.toNat
      | .error _ => false
    | [] => false
  verifyMessage inputs.length secretLen weak

/-- Check that the shares rebuild a secret, exactly as `recoverSecret` does, and say so without
returning the secret: the message only has the number of shares and the secret's length. -/
def verifyShares (inputs : List (String × String)) : Except String String := do
  let secret ← recoverSecret inputs
  pure (verifyReport inputs secret.length)

/-- The name of a share format: `qs1`, `qs2` or `qs3`. -/
def fmtName (fmt : Fmt) : String := String.ofList (tag fmt)

/-- A set id as 8 hex digits, as in the hex form of a share. -/
def setIdHex (setId : UInt32) : String := String.ofList (Hex.encode (Crc32.toBytes setId))

/-- What `info` reads from one share: everything except the payload bytes, of which only the
number is kept. All of it is written in the clear in the share, so none of it is secret. -/
structure ShareInfo where
  /-- The share format. -/
  fmt : Fmt
  /-- The threshold of the split. -/
  k : UInt8
  /-- The share index. -/
  x : GF256
  /-- The set id. -/
  setId : UInt32
  /-- The number of payload bytes. -/
  len : Nat

/-- What `info` reads from a share record. -/
def infoOf (r : ShareRecord) : ShareInfo := ⟨r.fmt, r.k, r.share.x, r.setId, r.share.ys.length⟩

/-- What one share says about itself. -/
def describeInfo (isHex : Bool) (r : ShareInfo) : String :=
  let extra := tagBytes r.fmt r.k.toNat
  let size := if r.len < extra then
      s!"payload of {bytesText r.len} (too short for {fmtName r.fmt})"
    else s!"secret of {bytesText (r.len - extra)}"
  s!"{fmtName r.fmt} {if isHex then "hex" else "word"} share, set {setIdHex r.setId}, \
    index {r.x.val.toNat}, threshold {r.k.toNat}, {size}"

/-- The lines of `info` for shares already read (label, whether in the hex form, and what was
read or the error): one line per share, then whether there are enough of them. The `Bool` is
`false` if a share could not be read. -/
def describeInfos (decoded : List (String × Bool × Except String ShareInfo)) :
    List String × Bool :=
  let lines := decoded.map fun (label, isHex, d) =>
    match d with
    | .ok r => s!"{label}: {describeInfo isHex r}"
    | .error msg => msg
  let records := decoded.filterMap fun (_, _, d) => d.toOption
  let allRead := records.length == decoded.length
  let summary := match records with
    | [] => "no readable share"
    | first :: _ =>
      if records.all fun r => r.setId == first.setId && r.k == first.k && r.fmt == first.fmt then
        let have_ := (records.map (·.x)).eraseDups.length
        let k := first.k.toNat
        let count := if have_ == 1 then "1 share" else s!"{have_} different shares"
        if have_ ≥ k then
          s!"{count} of set {setIdHex first.setId}: enough to rebuild the secret (threshold {k})"
        else
          s!"{count} of set {setIdHex first.setId}: {k - have_} more needed to rebuild the \
            secret (threshold {k})"
      else
        "the shares are not all from the same split (set id, threshold or format differ)"
  (lines ++ [summary], allRead)

/-- Describe each share (`info`), then say whether there are enough of them. Unlike `combine`,
this keeps going past a share that cannot be read; the `Bool` is `false` if there was one.
Nothing is combined, so no secret is rebuilt, and whether the shares fit together is not checked
(`verifyShares` does that). -/
def describeShares (inputs : List (String × String)) : Except String (List String × Bool) := do
  if inputs.isEmpty then throw "no shares given"
  pure (describeInfos (inputs.map fun (label, s) =>
    (label, looksHex (trimWs s), (decodeShare label s).map infoOf)))

/-! ## From input text to share strings -/

/-- `true` if the text is empty or only whitespace: what `(trimWs s).isEmpty` says, without
building the trimmed text (`isBlank_eq`). -/
def isBlank (s : String) : Bool := s.all Char.isWhitespace

/-- Position of the first byte from `i` on that is not whitespace (at most `n` steps). -/
def skipWs (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i =>
    let b := bs.get! i
    if b == 32 || b == 9 || b == 13 || b == 10 then skipWs bs n (i + 1) else i

/-- Position after the last byte before `j` that is not whitespace (at most `n` steps). -/
def skipWsEnd (bs : ByteArray) : Nat → Nat → Nat
  | 0, j => j
  | n + 1, j =>
    let b := bs.get! (j - 1)
    if j > 0 && (b == 32 || b == 9 || b == 13 || b == 10) then skipWsEnd bs n (j - 1) else j

/-- Do the bytes from `i` to `j` contain a `-` (`dash`) and no whitespace (`ok`)? -/
def scanHex (bs : ByteArray) (j : Nat) : Nat → Nat → Bool → Bool
  | 0, _, dash => dash
  | n + 1, i, dash =>
    if i ≥ j then dash
    else
      let b := bs.get! i
      if b == 32 || b == 9 || b == 13 || b == 10 then false
      else scanHex bs j n (i + 1) (dash || b == 45)

/-- What `looksHex (trimWs s)` says, read from the UTF-8 bytes of `s` without building lists of
characters. (Whitespace and `-` are single bytes in UTF-8, and no byte of a longer character
equals them, so looking at bytes gives the same answer as looking at characters.) Only used to
decide how a file is cut into shares; the tests compare it with `looksHex (trimWs s)`. -/
def looksHexBytes (bs : ByteArray) : Bool :=
  let i := skipWs bs bs.size 0
  let j := skipWsEnd bs bs.size bs.size
  scanHex bs j bs.size i false

/-- `looksHexBytes` on the UTF-8 bytes of a text. -/
def looksHexLine (s : String) : Bool := looksHexBytes s.toUTF8

/-- Loop for `lineRanges`: `start` is where the current line begins, `i` the byte looked at. -/
def lineRangesFrom (bs : ByteArray) : Nat → Nat → Nat → Array (Nat × Nat) → List (Nat × Nat)
  | 0, start, _, acc => (acc.push (start, bs.size)).toList
  | n + 1, start, i, acc =>
    if i ≥ bs.size then (acc.push (start, bs.size)).toList
    else if bs.get! i == 10 then lineRangesFrom bs n (i + 1) (i + 1) (acc.push (start, i))
    else lineRangesFrom bs n start (i + 1) acc

/-- The lines of the bytes from `start` on, as byte ranges `(from, to)` without the line feeds.
(A line feed is a single byte in UTF-8, and no byte of a longer character equals it.) -/
def lineRanges (bs : ByteArray) (start : Nat) : List (Nat × Nat) :=
  lineRangesFrom bs bs.size start start #[]

/-- The size of a UTF-8 byte order mark at the start of the bytes: 3, or 0 if there is none. -/
def bomSize (bs : ByteArray) : Nat :=
  if bs.size ≥ 3 && bs.get! 0 == 0xEF && bs.get! 1 == 0xBB && bs.get! 2 == 0xBF then 3 else 0

/-- Bytes `a` to `b` as text. (Empty if they are not UTF-8, which does not happen for a line or
the whole of a text.) -/
def sliceText (bs : ByteArray) (a b : Nat) : String :=
  (String.fromUTF8? (bs.extract a b)).getD ""

/-- The non-blank lines of a text (given as its UTF-8 bytes): line number (counting from 1),
byte range, and whether the line looks like a hex share. The lines are not copied out of the
text: a share can be megabytes long, and a file can hold many. -/
def numberedRanges (bs : ByteArray) : List (Nat × Nat × Nat × Bool) :=
  (lineRanges bs (bomSize bs)).zipIdx.filterMap fun ((a, b), i) =>
    let l := sliceText bs a b
    if isBlank l then none else some (i + 1, a, b, looksHexLine l)

/-- The shares on stdin (given as UTF-8 bytes): one per non-blank line, labelled by line number,
as byte ranges (`sliceText` gives the share). -/
def stdinShareRanges (bs : ByteArray) : List (String × Nat × Nat) :=
  (numberedRanges bs).map fun (n, a, b, _) => (s!"stdin line {n}", a, b)

/-- The shares on stdin: one per non-blank line, labelled by line number. -/
def stdinShares (text : String) : List (String × String) :=
  (stdinShareRanges text.toUTF8).map fun (label, a, b) => (label, sliceText text.toUTF8 a b)

/-- The shares in the file `name` with contents `bs` (UTF-8 bytes), as byte ranges (`sliceText`
gives the share).

A file usually holds one share, and a word share may be wrapped over several lines, so the whole
file is one share when it has a single non-blank line or reads as one share. A file may also hold
several shares, one per line (what `split` prints): that is how it is read when every line looks
like a hex share, or when the file as a whole is not a share but at least one of its lines is.
Then each share is labelled with its line number.

`isShare label a b` says whether bytes `a` to `b` read as a share: `decodeShare` succeeds on
them (`fileShares`), or the executable's reader does, which is the same. -/
def fileShareRanges (isShare : String → Nat → Nat → Bool) (name : String) (bs : ByteArray) :
    List (String × Nat × Nat) :=
  let whole := [(name, bomSize bs, bs.size)]
  let lines := numberedRanges bs
  let perLine := lines.map fun (n, a, b, _) => (s!"{name} line {n}", a, b)
  if lines.length ≤ 1 then whole
  else if lines.all fun (_, _, _, hex) => hex then perLine
  else if isShare name (bomSize bs) bs.size then whole
  else if perLine.any fun (label, a, b) => isShare label a b then perLine
  else whole

/-- The shares in the file `name` with contents `text` (see `fileShareRanges`). -/
def fileShares (name text : String) : List (String × String) :=
  (fileShareRanges (fun label a b => (decodeShare label (sliceText text.toUTF8 a b)).toBool)
    name text.toUTF8).map fun (label, a, b) => (label, sliceText text.toUTF8 a b)

end QedShare.Cli
