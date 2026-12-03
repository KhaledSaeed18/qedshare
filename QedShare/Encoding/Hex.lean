/-!
# Hexadecimal

Bytes ⇄ lowercase hex characters. Decoding also accepts uppercase, so shares survive being typed
by hand or "fixed" by an editor. Works on `List Char` so that round-trip proofs are simple
inductions; the share format turns the result into a `String` at the very end.
-/

namespace QedShare
namespace Hex

/-- The lowercase hex digit for the low 4 bits of `n`. -/
def digit (n : UInt8) : Char :=
  match n &&& 0xF with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- The value of a hex digit (either case), or `none` for any other character. -/
def undigit (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

/-- Two hex characters for one byte, high nibble first. -/
def encodeByte (b : UInt8) : List Char := [digit (b >>> 4), digit b]

/-- Hex encoding of a list of bytes. -/
def encode : List UInt8 → List Char
  | [] => []
  | b :: bs => encodeByte b ++ encode bs

/-- Decode hex characters (an even number of hex digits) back to bytes. -/
def decode : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest => do
    let h ← undigit hi
    let l ← undigit lo
    let bs ← decode rest
    return (h <<< 4 ||| l) :: bs
  | [_] => none

/-! ## Tail-recursive versions for compiled code

`encode` and `decode` recurse once per byte, so on a large secret the compiled code would run
out of stack. The versions below use a loop with an accumulator. Each `@[csimp]` theorem proves
it equal to the specification above, and the compiler then uses it in place of the
specification. The proofs keep talking about `encode` / `decode`. -/

/-- Loop for `decodeTR`: decoded bytes so far are in `acc`. -/
def decodeAux : List Char → Array UInt8 → Option (List UInt8)
  | [], acc => some acc.toList
  | [_], _ => none
  | hi :: lo :: rest, acc =>
    match undigit hi, undigit lo with
    | some h, some l => decodeAux rest (acc.push (h <<< 4 ||| l))
    | _, _ => none

/-- Tail-recursive `decode`. -/
def decodeTR (cs : List Char) : Option (List UInt8) := decodeAux cs #[]

/-- The loop `decodeAux` decodes like `decode`, after the bytes already collected. -/
theorem decodeAux_eq (cs : List Char) (acc : Array UInt8) :
    decodeAux cs acc = (decode cs).map (acc.toList ++ ·) := by
  induction cs, acc using decodeAux.induct with
  | case1 acc => simp [decodeAux, decode]
  | case2 c acc => simp [decodeAux, decode]
  | case3 hi lo rest acc h l hh hl ih =>
    simp only [decodeAux, decode, hh, hl, ih, Array.toList_push,
      List.append_assoc, List.singleton_append]
    cases decode rest <;> rfl
  | case4 hi lo rest acc hne =>
    simp only [decodeAux, decode]
    cases hh : undigit hi <;> cases hl : undigit lo <;> simp_all

/-- The loop version computes exactly `decode` (`@[csimp]`: compiled code runs it). -/
@[csimp] theorem decode_eq_decodeTR : @decode = @decodeTR := by
  funext cs
  simp [decodeTR, decodeAux_eq]

/-- Hex encoding as a `flatMap` (which Lean's compiler already runs as a loop). -/
def encodeTR (bs : List UInt8) : List Char := bs.flatMap encodeByte

/-- The `flatMap` version computes exactly `encode` (`@[csimp]`: compiled code runs it). -/
@[csimp] theorem encode_eq_encodeTR : @encode = @encodeTR := by
  funext bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode, encodeTR, ih] at *

/-- Decoding one encoded byte gives the byte back (checked for all 256 bytes). -/
theorem decode_encodeByte (b : UInt8) :
    (do let h ← undigit (digit (b >>> 4)); let l ← undigit (digit b); return h <<< 4 ||| l)
      = some b := by
  revert b; decide

/-- Hex decoding inverts hex encoding. -/
theorem decode_encode (bs : List UInt8) : decode (encode bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := decode_encodeByte b
    simp only [encode, encodeByte, List.cons_append, List.nil_append, decode, ih] at hb ⊢
    revert hb
    cases undigit (digit (b >>> 4)) <;> cases undigit (digit b) <;> simp_all

/-- Hex encoding never produces a `-` (so `-` can separate fields). -/
theorem dash_not_mem_encode (bs : List UInt8) : '-' ∉ encode bs := by
  induction bs with
  | nil => simp [encode]
  | cons b bs ih =>
    have hd : ∀ n : UInt8, digit n ≠ '-' := by intro n; unfold digit; split <;> decide
    simp only [encode, encodeByte, List.cons_append, List.nil_append, List.mem_cons, ih, not_or,
      or_false]
    exact ⟨fun h => hd _ h.symm, fun h => hd _ h.symm⟩

end Hex
end QedShare
