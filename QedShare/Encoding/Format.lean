import QedShare.Shamir.Share
import QedShare.Encoding.Crc32
import QedShare.Encoding.Hex

/-!
# Share text formats `qs1`, `qs2` and `qs3`

```
qs1-<setid>-<k>-<x>-<payload>-<checksum>
qs2-<setid>-<k>-<x>-<payload>-<checksum>
qs3-<setid>-<k>-<x>-<payload>-<token>-<checksum>
```

All fields are lowercase hex ([README: Share format](https://github.com/KhaledSaeed18/qedshare#share-format)):

| Field      | Bytes      | Meaning                                                |
|------------|------------|--------------------------------------------------------|
| `qs1`/`qs2`/`qs3` | —   | Format tag and version                                 |
| `setid`    | 4          | Random, the same for every share of one split          |
| `k`        | 1          | Threshold                                              |
| `x`        | 1          | Share index (never 0 for shares made by `split`)       |
| `payload`  | any        | One byte per byte of `secret ‖ tag`                    |
| `token`    | 16 (`qs3`) | The share's token `G(x)` (`Token.lean`); not interpolated |
| `checksum` | 4          | CRC-32 of `setid ‖ k ‖ x ‖ payload` (accidents only); for `qs2`, of `2 ‖ setid ‖ k ‖ x ‖ payload`; for `qs3`, of `3 ‖ setid ‖ k ‖ x ‖ payload ‖ token` |

The versions differ in what protects the secret: `qs1` carries a 4-byte CRC-32 of the secret
(`Tag.lean`), `qs2` a 32-byte AMD tag (`Amd.lean`), and `qs3` the AMD tag over the secret and a
token polynomial, plus a token per share (`Token.lean`), which catches a forged share with exactly
`k` shares in every case. `split` writes `qs3`; `combine` reads all three.

`decode_encode` proves that decoding an encoded share gives back exactly the same record.
-/

namespace QedShare
namespace Encoding

open Shamir

/-- The share format version: `v1` (`qs1`, CRC-32 secret tag), `v2` (`qs2`, AMD tag) or `v3`
(`qs3`, AMD tag and share tokens). -/
inductive Fmt where
  /-- `qs1`: the secret tag is CRC-32. -/
  | v1
  /-- `qs2`: the secret tag is the AMD tag over GF(2¹²⁸). -/
  | v2
  /-- `qs3`: the AMD tag over the secret and the token polynomial, and a token per share. -/
  | v3
  deriving DecidableEq, Repr, Inhabited

/-- Token bytes in a share: 16 for `qs3`, none before. -/
def tokenLen : Fmt → Nat
  | .v3 => 16
  | _ => 0

/-- A share together with the metadata written next to it. -/
structure ShareRecord where
  /-- Random identifier shared by all shares of one split. -/
  setId : UInt32
  /-- The threshold of the split. -/
  k : UInt8
  /-- The share itself. -/
  share : Share
  /-- The format version. -/
  fmt : Fmt
  /-- The share's token (`tokenLen fmt` bytes: 16 for `qs3`, empty before). -/
  token : List GF256
  deriving DecidableEq, Repr, Inhabited

/-- Why a share string could not be decoded. -/
inductive DecodeError where
  /-- Not six `-`-separated fields (seven for `qs3`). -/
  | badLayout
  /-- The first field is not `qs1`, `qs2` or `qs3`. -/
  | unknownTag
  /-- A field is not valid hex, or has the wrong length. -/
  | badField
  /-- The checksum does not match: the share was mistyped or damaged. -/
  | badChecksum
  deriving DecidableEq, Repr

/-- The format tag: `qs1`, `qs2` or `qs3`. -/
def tag : Fmt → List Char
  | .v1 => ['q', 's', '1']
  | .v2 => ['q', 's', '2']
  | .v3 => ['q', 's', '3']

/-- Read the format tag. -/
def fmtOfTag (t : List Char) : Option Fmt :=
  if t = tag .v1 then some .v1 else if t = tag .v2 then some .v2
  else if t = tag .v3 then some .v3 else none

/-- Reading a written tag gives its format. -/
theorem fmtOfTag_tag (f : Fmt) : fmtOfTag (tag f) = some f := by
  cases f <;> decide

/-- No tag contains `-`. -/
theorem dash_not_mem_tag (f : Fmt) : '-' ∉ tag f := by
  cases f <;> decide

/-- Split a character list at every `-`. -/
def splitDash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '-' then [] :: splitDash cs
    else match splitDash cs with
      | [] => [[c]]
      | f :: fs => (c :: f) :: fs

/-! ### Tail-recursive `splitDash` for compiled code

`splitDash` recurses once per character, which overflows the stack on very long shares. The loop
below is proved equal to it (`splitDash_eq_splitDashTR`, `@[csimp]`), so the compiler uses the
loop and the proofs keep using `splitDash`. -/

/-- Put `p` in front of the first field (or make it the only field). -/
def prependHead (p : List Char) : List (List Char) → List (List Char)
  | [] => [p]
  | f :: fs => (p ++ f) :: fs

/-- Loop for `splitDashTR`: `acc` holds the finished fields, `cur` the current field reversed. -/
def splitDashAux : List Char → List Char → Array (List Char) → List (List Char)
  | [], cur, acc => (acc.push cur.reverse).toList
  | c :: cs, cur, acc =>
    if c = '-' then splitDashAux cs [] (acc.push cur.reverse)
    else splitDashAux cs (c :: cur) acc

/-- Tail-recursive `splitDash`. -/
def splitDashTR (cs : List Char) : List (List Char) := splitDashAux cs [] #[]

/-- `splitDash` always returns at least one field. -/
theorem splitDash_ne_nil (cs : List Char) : splitDash cs ≠ [] := by
  cases cs with
  | nil => simp [splitDash]
  | cons c cs =>
    unfold splitDash
    split
    · simp
    · split <;> simp

/-- A character other than `-` goes to the front of the first field. -/
theorem splitDash_cons_of_ne (c : Char) (cs : List Char) (h : c ≠ '-') :
    splitDash (c :: cs) = prependHead [c] (splitDash cs) := by
  simp only [splitDash, h, ite_false]
  cases splitDash cs <;> rfl

/-- Prepending to the first field twice is prepending the concatenation once. -/
theorem prependHead_prependHead (a b : List Char) (l : List (List Char)) :
    prependHead a (prependHead b l) = prependHead (a ++ b) l := by
  cases l <;> simp [prependHead]

/-- Prepending nothing to a non-empty field list changes nothing. -/
theorem prependHead_nil (l : List (List Char)) (h : l ≠ []) : prependHead [] l = l := by
  cases l with
  | nil => contradiction
  | cons f fs => simp [prependHead]

/-- The loop `splitDashAux` computes `splitDash`, after the fields already collected. -/
theorem splitDashAux_eq (cs cur : List Char) (acc : Array (List Char)) :
    splitDashAux cs cur acc = acc.toList ++ prependHead cur.reverse (splitDash cs) := by
  induction cs generalizing cur acc with
  | nil => simp [splitDashAux, splitDash, prependHead]
  | cons c cs ih =>
    by_cases h : c = '-'
    · subst h
      simp only [splitDashAux, ↓reduceIte, ih, List.reverse_nil]
      rw [prependHead_nil _ (splitDash_ne_nil cs)]
      simp [splitDash, prependHead]
    · simp [splitDashAux, h, ih, splitDash_cons_of_ne c cs h, prependHead_prependHead]

/-- The loop computes exactly `splitDash`; the compiler uses it in place of `splitDash`. -/
@[csimp] theorem splitDash_eq_splitDashTR : @splitDash = @splitDashTR := by
  funext cs
  simp [splitDashTR, splitDashAux_eq, prependHead_nil _ (splitDash_ne_nil cs)]

/-- Read 4 big-endian bytes as a `UInt32`. -/
def fromBytes4 : List UInt8 → Option UInt32
  | [a, b, c, d] =>
    some ((a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32)
  | _ => none

/-- The bytes covered by the checksum: `setid ‖ k ‖ x ‖ payload ‖ token`, preceded by the version
byte `2` for `qs2` and `3` for `qs3` (so a mistyped tag fails the checksum). -/
def checkedBytes (r : ShareRecord) : List UInt8 :=
  (match r.fmt with | .v1 => [] | .v2 => [2] | .v3 => [3]) ++
    (Crc32.toBytes r.setId ++ [r.k, r.share.x.val] ++ r.share.ys.map (·.val) ++
      r.token.map (·.val))

/-- The checksum of a record. -/
def checksum (r : ShareRecord) : UInt32 := Crc32.crc32 (checkedBytes r)

/-- The token field with its leading `-` (only in `qs3`). -/
def tokenField (r : ShareRecord) : List Char :=
  match r.fmt with
  | .v3 => '-' :: Hex.encode (r.token.map (·.val))
  | _ => []

/-- Encode a record as characters. -/
def encodeChars (r : ShareRecord) : List Char :=
  tag r.fmt ++ '-' :: Hex.encode (Crc32.toBytes r.setId) ++ '-' :: Hex.encode [r.k] ++
    '-' :: Hex.encode [r.share.x.val] ++ '-' :: Hex.encode (r.share.ys.map (·.val)) ++
    tokenField r ++ '-' :: Hex.encode (Crc32.toBytes (checksum r))

/-- Encode a record as a share string `qs1-…`, `qs2-…` or `qs3-…`. -/
def encode (r : ShareRecord) : String := String.ofList (encodeChars r)

/-- Decode the fields after the tag (`tk` is the token field, empty before `qs3`). -/
def decodeFields (f : Fmt) (sid kk xx pl tk cc : List Char) : Except DecodeError ShareRecord :=
  match Hex.decode sid >>= fromBytes4, Hex.decode kk, Hex.decode xx, Hex.decode pl,
      Hex.decode tk, Hex.decode cc >>= fromBytes4 with
  | some setId, some [k], some [x], some payload, some token, some crc =>
    if token.length ≠ tokenLen f then .error .badField
    else
      let r : ShareRecord := ⟨setId, k, ⟨⟨x⟩, payload.map GF256.mk⟩, f, token.map GF256.mk⟩
      if checksum r = crc then .ok r else .error .badChecksum
  | _, _, _, _, _, _ => .error .badField

/-- Decode characters into a record, checking layout, tag, field lengths and checksum. -/
def decodeChars (cs : List Char) : Except DecodeError ShareRecord :=
  match splitDash cs with
  | [t, sid, kk, xx, pl, cc] =>
    match fmtOfTag t with
    | none => .error .unknownTag
    | some .v3 => .error .badLayout
    | some f => decodeFields f sid kk xx pl [] cc
  | [t, sid, kk, xx, pl, tk, cc] =>
    match fmtOfTag t with
    | none => .error .unknownTag
    | some .v3 => decodeFields .v3 sid kk xx pl tk cc
    | some _ => .error .badLayout
  | _ => .error .badLayout

/-- Decode a share string. (The CLI trims surrounding whitespace before calling this.) -/
def decode (s : String) : Except DecodeError ShareRecord := decodeChars s.toList

/-! ## Round trip -/

/-- Text without `-` is a single field. -/
theorem splitDash_of_not_mem (f : List Char) (h : '-' ∉ f) : splitDash f = [f] := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitDash, Ne.symm h.1, ih h.2]

/-- A field without `-`, then `-`, then the rest: the field comes first, then the rest's fields. -/
theorem splitDash_append (f rest : List Char) (h : '-' ∉ f) :
    splitDash (f ++ '-' :: rest) = f :: splitDash rest := by
  induction f with
  | nil => simp [splitDash]
  | cons c f ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitDash, Ne.symm h.1, ih h.2]

/-- Reading back the 4 bytes of a 32-bit word gives the word. -/
theorem fromBytes4_toBytes (w : UInt32) : fromBytes4 (Crc32.toBytes w) = some w := by
  simp only [Crc32.toBytes, fromBytes4, Option.some.injEq]
  bv_decide

/-- Decoding an encoded share gives back exactly the same record (whose token has the length its
format needs: 16 bytes for `qs3`, none before). -/
theorem decodeChars_encodeChars (r : ShareRecord) (h : r.token.length = tokenLen r.fmt) :
    decodeChars (encodeChars r) = .ok r := by
  obtain ⟨setId, k, ⟨⟨x⟩, ys⟩, f, tok⟩ := r
  have hd := Hex.dash_not_mem_encode
  have htag := dash_not_mem_tag f
  cases f with
  | v3 =>
    simp only [encodeChars, tokenField, decodeChars, List.append_assoc, List.cons_append]
    rw [splitDash_append _ _ htag, splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_append _ _ (hd _), splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_of_not_mem _ (hd _)]
    simp only [tokenLen] at h
    simp [fmtOfTag_tag, decodeFields, Hex.decode_encode, fromBytes4_toBytes, List.map_map,
      Function.comp_def, h, tokenLen]
  | v1 | v2 =>
    simp only [tokenLen, List.length_eq_zero_iff] at h
    subst h
    simp only [encodeChars, tokenField, decodeChars, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [splitDash_append _ _ htag, splitDash_append _ _ (hd _), splitDash_append _ _ (hd _),
      splitDash_append _ _ (hd _), splitDash_append _ _ (hd _), splitDash_of_not_mem _ (hd _)]
    simp [fmtOfTag_tag, decodeFields, Hex.decode_encode, fromBytes4_toBytes, List.map_map,
      Function.comp_def, tokenLen, Hex.decode]

/-- Decoding an encoded share gives back exactly the same record (token of the right length). -/
theorem decode_encode (r : ShareRecord) (h : r.token.length = tokenLen r.fmt) :
    decode (encode r) = .ok r := by
  simp only [decode, encode, String.toList_ofList, decodeChars_encodeChars r h]

end Encoding
end QedShare
