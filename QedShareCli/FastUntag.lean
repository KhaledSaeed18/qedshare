import QedShareCli.FastDecode

/-!
# Checking the secret tag on a byte array

`untagSecret` (in `Pipeline`) checks and removes the tag of the rebuilt bytes, given as a
`List GF256`: for `qs3`, the AMD tag over GF(2¹²⁸) and the token of every share. The list, its
16-byte blocks and the result each cost tens of megabytes for a 1 MiB secret.

`untagBytes` does the same on a `ByteArray`. The AMD tag is computed block by block, reading 16
bytes at a time from the array, and the secret is returned as a slice of the array.
The old formats are read from the array too: the AMD tag alone for `qs2`, and the CRC-32 of
`qs1`. `untagBytes_eq` proves it returns exactly what `untagSecret` returns on the list of the
bytes.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-- Bytes `i` to `j` of the array, as field elements. -/
def sliceOf (e : ByteArray) (i j : Nat) : List GF256 :=
  (e.extract i j).data.toList.map GF256.mk

/-- Horner's rule over blocks `n − 1, …, 0` (block `i` is `blk i`): the loop of `Amd.hornerX`,
without a list of blocks. -/
def hornerRev (blk : Nat → GF2_128) (x : GF2_128) : Nat → GF2_128 → GF2_128
  | 0, acc => acc
  | n + 1, acc => hornerRev blk x n (blk n + x * acc)

/-- The AMD tag of the first `slen` bytes of `e` under the key `x` (`amdTagOf_eq`). -/
def amdTagOf (e : ByteArray) (slen : Nat) (x : GF2_128) : GF2_128 :=
  let nb := (slen + 15) / 16
  Amd.powAcc x (Amd.chooseD nb + 2) 1 +
    x * hornerRev (fun i => ByteCoords.ofBytes (sliceOf e (16 * i) (min (16 * i + 16) slen))) x nb 0

/-- Check and remove the secret tag of the rebuilt bytes `e` (and, for `qs3`, check the tokens
of the shares used). Returns exactly what `untagSecret` returns (`untagBytes_eq`). -/
def untagBytes (fmt : Fmt) (k : Nat) (e : ByteArray) (toks : List (GF256 × List GF256)) :
    Option ByteArray :=
  match fmt with
  | .v3 =>
    if e.size < 32 then none
    else
      let slen := e.size - 32
      let x : GF2_128 := ByteCoords.ofBytes (sliceOf e slen (slen + 16))
      if sameBytes (ByteCoords.toBytes (amdTagOf e slen x)) (sliceOf e (e.size - 16) e.size) then
        if slen < 16 * k then none
        else
          let G := Token.coeffsOf k (sliceOf e (slen - 16 * k) slen)
          if Token.tokensOk G toks then some (e.extract 0 (slen - 16 * k)) else none
      else none
  | .v2 =>
    if e.size < 32 then none
    else
      let slen := e.size - 32
      let x : GF2_128 := ByteCoords.ofBytes (sliceOf e slen (slen + 16))
      if sameBytes (ByteCoords.toBytes (amdTagOf e slen x)) (sliceOf e (e.size - 16) e.size) then
        some (e.extract 0 slen)
      else none
  | .v1 =>
    if e.size < 4 then none
    else
      let crc := crcInto e (e.size - 4) 0 0xFFFFFFFF ^^^ 0xFFFFFFFF
      if (e.extract (e.size - 4) e.size).data.toList = Crc32.toBytes crc then
        some (e.extract 0 (e.size - 4))
      else none

/-! ## `untagBytes = untagSecret` -/

/-- A slice of the array is the same slice of the list of its bytes. -/
theorem sliceOf_eq (e : ByteArray) (i j : Nat) :
    sliceOf e i j = ((e.data.toList.map GF256.mk).take j).drop i := by
  simp [sliceOf, ByteArray.data_extract, List.map_drop, List.map_take, List.drop_take]

/-- Reading the first `n` bytes of an array one by one gives the first `n` of its bytes. -/
theorem map_get!_range_take (a : ByteArray) (n : Nat) (h : n ≤ a.size) :
    (List.range' 0 n).map a.get! = a.data.toList.take n := by
  obtain ⟨data⟩ := a
  apply List.ext_getElem
  · simp [ByteArray.size] at h ⊢; omega
  · intro i h1 h2
    have hi : i < data.size := by
      simp [ByteArray.size] at h h1; omega
    simp [ByteArray.get!, hi]

/-- `hornerRev` is the fold of `Amd.hornerX` over the list of blocks. -/
theorem hornerRev_eq (blk : Nat → GF2_128) (x : GF2_128) (n : Nat) (acc : GF2_128) :
    hornerRev blk x n acc
      = ((List.range n).map blk).reverse.foldl (fun acc b => b + x * acc) acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [hornerRev, ih, List.range_succ]

/-- Block `i` of the first `s` elements: 16 elements from `a`, cut at `s`. -/
theorem take_drop_take {α : Type} (L : List α) (a s : Nat) :
    ((L.take s).drop a).take 16 = (L.take (min (a + 16) s)).drop a := by
  rw [List.drop_take, List.drop_take, List.take_take]
  congr 1
  omega

/-- `amdTagOf` is `Amd.tag` of the first `slen` bytes. -/
theorem amdTagOf_eq (e : ByteArray) (slen : Nat) (h : slen ≤ e.size) (x : GF2_128) :
    amdTagOf e slen x = Amd.tag ((e.data.toList.map GF256.mk).take slen) x := by
  have hlen : ((e.data.toList.map GF256.mk).take slen).length = slen := by
    simp [ByteArray.size_data]
    omega
  simp only [amdTagOf, Amd.tag, Amd.hornerX, Amd.blocks, hornerRev_eq, hlen, List.length_map,
    List.length_range, sliceOf_eq, take_drop_take]

/-- **`untagBytes` computes exactly `untagSecret`.** For every format, threshold, byte array and
tokens, `untagBytes` returns what `untagSecret` returns on the list of the bytes, as a byte
array. -/
theorem untagBytes_eq (fmt : Fmt) (k : Nat) (e : ByteArray) (toks : List (GF256 × List GF256)) :
    untagBytes fmt k e toks
      = (untagSecret fmt k (e.data.toList.map GF256.mk) toks).map List.toByteArray := by
  cases fmt with
  | v1 =>
    have hL : e.data.toList.length = e.size := by simp [ByteArray.size_data]
    simp only [untagBytes, untagSecret, stripTag, List.map_map, Function.comp_def, List.map_id',
      hL, crcInto_eq, map_get!_range_take e _ (Nat.sub_le _ _), Crc32.crc32]
    by_cases h4 : e.size < 4
    · simp [h4]
    simp only [h4, ↓reduceIte]
    have hd : (e.extract (e.size - 4) e.size).data.toList = e.data.toList.drop (e.size - 4) := by
      simp [ByteArray.data_extract, List.take_of_length_le, hL]
    rw [hd]
    split
    case isFalse => rfl
    simp only [Option.map, Option.some.injEq]
    apply ByteArray.ext
    simp [ByteArray.data_extract]
    apply Array.toList_inj.mp
    simp
  | v2 =>
    have hL : (e.data.toList.map GF256.mk).length = e.size := by simp [ByteArray.size_data]
    generalize hLdef : e.data.toList.map GF256.mk = L at hL
    simp only [untagBytes, untagSecret, Amd.decode, hL]
    by_cases h32 : e.size < 32
    · simp [h32]
    simp only [h32, ↓reduceIte]
    have hx : sliceOf e (e.size - 32) (e.size - 32 + 16) = (L.drop (e.size - 32)).take 16 := by
      rw [sliceOf_eq, hLdef, List.drop_take]
      congr 1
      omega
    have ht : sliceOf e (e.size - 16) e.size = L.drop (e.size - 16) := by
      rw [sliceOf_eq, hLdef, List.take_of_length_le (by omega)]
    rw [hx, ht, amdTagOf_eq e _ (by omega), hLdef]
    split
    case isFalse => rfl
    simp only [Option.map, Option.some.injEq]
    apply ByteArray.ext
    rw [← hLdef]
    simp [ByteArray.data_extract, List.map_map, Function.comp_def, List.map_take]
    apply Array.toList_inj.mp
    simp
  | v3 =>
    have hL : (e.data.toList.map GF256.mk).length = e.size := by simp [ByteArray.size_data]
    generalize hLdef : e.data.toList.map GF256.mk = L at hL
    simp only [untagBytes, untagSecret, Token.decode, Amd.decode, hL]
    by_cases h32 : e.size < 32
    · simp [h32]
    simp only [h32, ↓reduceIte]
    have hx : sliceOf e (e.size - 32) (e.size - 32 + 16) = (L.drop (e.size - 32)).take 16 := by
      rw [sliceOf_eq, hLdef, List.drop_take]
      congr 1
      omega
    have ht : sliceOf e (e.size - 16) e.size = L.drop (e.size - 16) := by
      rw [sliceOf_eq, hLdef, List.take_of_length_le (by omega)]
    rw [hx, ht, amdTagOf_eq e _ (by omega), hLdef]
    split
    case isFalse => rfl
    have hm : (L.take (e.size - 32)).length = e.size - 32 := by
      rw [List.length_take]; omega
    simp only [hm, Option.map]
    split
    case isTrue => rfl
    rw [sliceOf_eq, hLdef]
    split
    case isFalse => rfl
    simp only [Option.some.injEq]
    apply ByteArray.ext
    rw [← hLdef]
    simp [ByteArray.data_extract, List.map_map, Function.comp_def, List.take_take, List.map_take]
    apply Array.toList_inj.mp
    simp

end QedShare.Cli
