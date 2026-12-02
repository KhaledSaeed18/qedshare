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
