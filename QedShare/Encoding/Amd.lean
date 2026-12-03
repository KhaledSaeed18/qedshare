import QedShare.Field.Tower
import QedShare.Shamir.Combine

/-!
# AMD tag over GF(2¹²⁸) (share format `qs2`)

Before splitting, the secret `s` (`L` bytes) is extended to

```
E = s ‖ x ‖ t        (L + 32 bytes)
```

* `x` is a random GF(2¹²⁸) element (16 bytes, from the OS random number generator).
* `t = x^(D+2) + s₁·x + s₂·x² + ⋯ + s_d·x^d`, where `s₁ … s_d` are the 16-byte blocks of `s`
  (the last one padded with zeros for the computation only), and `D = chooseD d`.

`E` is split byte by byte like any secret. After combining, `decode` recomputes the tag and
refuses if it does not match. This is an *algebraic manipulation detection* (AMD) code
(Cramer, Dodis, Fehr, Padró, Wichs, EUROCRYPT 2008). Whatever shares are combined, the rebuilt
bytes are `a·E + β` (each byte times the same `a`, plus an offset), where `a` has one term per
honest share and `(a, β)` does not depend on `x`. The proof in `proofs/` shows that, for `a ≠ 0`,
such a change passes the check for at most `D + 2` of the `2¹²⁸` keys `x`, unless it changes
nothing. `D` is odd and `gcd(D + 1, 255) = 1`; the second condition handles `a ≠ 1`.
`a ≠ 0` holds when only one given share is honest, and `a = 1` when the forgers know or use at
most `k − 1` indices. Forgers with `k − 1` shares and two honest shares present can make
`a = 0`, which no tag can catch
([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)).

The secret length `L` is not stored: it is the payload length minus 32.
-/

namespace QedShare
namespace Amd

open Shamir

/-! ## The exponent `D` -/

/-- Offsets tried by `chooseD`: `D` is the first of `s, s + 2, …, s + 8` that works, where `s`
is the smallest odd number `≥ d`. -/
def offsets : List Nat := [0, 2, 4, 6, 8]

/-- `D` works when `gcd(D + 1, 255) = 1`. -/
def good (D : Nat) : Bool := Nat.gcd (D + 1) 255 == 1

/-- The smallest odd `D ≥ d` with `gcd(D + 1, 255) = 1`. -/
def chooseD (d : Nat) : Nat :=
  let s := if d % 2 = 1 then d else d + 1
  s + ((offsets.find? fun i => good (s + i)).getD 8)

/-- Among any 5 consecutive even numbers, one is coprime to 255 (checked on all residues). -/
theorem exists_good_offset (e : Nat) : ∃ i ∈ offsets, Nat.gcd (e + i) 255 = 1 := by
  have key : ∀ r < 255, ∃ i ∈ offsets, Nat.gcd ((r + i) % 255) 255 = 1 := by
    decide +kernel
  obtain ⟨i, hi, h⟩ := key (e % 255) (Nat.mod_lt _ (by decide))
  refine ⟨i, hi, ?_⟩
  rw [Nat.gcd_comm, Nat.gcd_rec, show (e + i) % 255 = (e % 255 + i) % 255 by omega]
  exact h

/-- `chooseD d` is odd, satisfies `gcd(D + 1, 255) = 1`, and lies between `d` and `d + 9`. -/
theorem chooseD_spec (d : Nat) :
    chooseD d % 2 = 1 ∧ Nat.gcd (chooseD d + 1) 255 = 1 ∧ d ≤ chooseD d ∧ chooseD d ≤ d + 9 := by
  simp only [chooseD]
  generalize hs : (if d % 2 = 1 then d else d + 1) = s
  have hs1 : s % 2 = 1 := by split at hs <;> omega
  have hs2 : d ≤ s ∧ s ≤ d + 1 := by split at hs <;> omega
  obtain ⟨i, hi, hgi⟩ := exists_good_offset (s + 1)
  cases hf : offsets.find? (fun i => good (s + i)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf i hi
    simp only [good, beq_iff_eq, show s + i + 1 = s + 1 + i by omega] at this
    exact this hgi
  | some j =>
    have hj := List.find?_some hf
    have hjm := List.mem_of_find?_eq_some hf
    simp only [good, beq_iff_eq] at hj
    simp only [Option.getD_some]
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hjm
    refine ⟨?_, hj, ?_, ?_⟩ <;> rcases hjm with h | h | h | h | h <;>
      subst h <;> omega

/-! ## Blocks and the tag -/

/-- The secret as 16-byte blocks, the last one padded with zeros. -/
def blocks (s : List GF256) : List GF2_128 :=
  (List.range ((s.length + 15) / 16)).map fun i =>
    ByteCoords.ofBytes ((s.drop (16 * i)).take 16)

/-- Loop for `blocksTR`: `acc` holds the blocks so far. -/
def blocksLoop : List GF256 → Array GF2_128 → List GF2_128
  | [], acc => acc.toList
  | b :: l, acc => blocksLoop ((b :: l).drop 16) (acc.push (ByteCoords.ofBytes ((b :: l).take 16)))
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- `blocks` in linear time (`blocks` itself drops `16·i` bytes for every block `i`). -/
def blocksTR (s : List GF256) : List GF2_128 := blocksLoop s #[]

/-- A non-empty list: its first block, then the blocks of the rest. -/
theorem blocks_cons_of_ne_nil (l : List GF256) (h : l ≠ []) :
    blocks l = ByteCoords.ofBytes (l.take 16) :: blocks (l.drop 16) := by
  have hl : l.length ≠ 0 := by simpa using h
  have hn : (l.length + 15) / 16 = ((l.length - 16) + 15) / 16 + 1 := by omega
  rw [blocks, blocks, List.length_drop, hn, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.cons.injEq, Nat.mul_zero, List.drop_zero, List.drop_drop,
    true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [show 16 * (i + 1) = 16 + 16 * i by omega]

/-- The loop computes `blocks`, after the blocks already collected. -/
theorem blocksLoop_eq : ∀ (l : List GF256) (acc : Array GF2_128),
    blocksLoop l acc = acc.toList ++ blocks l
  | [], acc => by simp [blocksLoop, blocks]
  | b :: l, acc => by
    rw [blocksLoop, blocksLoop_eq, blocks_cons_of_ne_nil (b :: l) (by simp)]
    simp
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The compiler uses the linear loop in place of `blocks`. -/
@[csimp] theorem blocks_eq_blocksTR : @blocks = @blocksTR := by
  funext s; simp [blocksTR, blocksLoop_eq]

/-- `x^n * acc`, with a loop (no deep recursion for large `n`). -/
def powAcc (x : GF2_128) : Nat → GF2_128 → GF2_128
  | 0, acc => acc
  | n + 1, acc => powAcc x n (acc * x)

/-- `b₁·x + b₂·x² + ⋯ + b_d·x^d` by Horner's rule (a loop over the reversed blocks). -/
def hornerX (x : GF2_128) (bs : List GF2_128) : GF2_128 :=
  x * bs.reverse.foldl (fun acc b => b + x * acc) 0

/-- The tag `t = x^(D+2) + Σᵢ sᵢ·xⁱ` with `D = chooseD d`, `d` the number of blocks. -/
def tag (s : List GF256) (x : GF2_128) : GF2_128 :=
  let bs := blocks s
  powAcc x (chooseD bs.length + 2) 1 + hornerX x bs

/-! ## Encode and decode -/

/-- `E = s ‖ x ‖ t`: the bytes that get split. `x` is the random key. -/
def encode (s : List GF256) (x : GF2_128) : List GF256 :=
  s ++ ByteCoords.toBytes x ++ ByteCoords.toBytes (tag s x)

/-- Recompute and check the tag: `some s` if `E = s ‖ x ‖ t` with the right `t`, `none`
otherwise (also when `E` is shorter than 32 bytes). The comparison is constant-time
(`sameBytes`). -/
def decode (e : List GF256) : Option (List GF256) :=
  if e.length < 32 then none
  else
    let s := e.take (e.length - 32)
    let x : GF2_128 := ByteCoords.ofBytes ((e.drop (e.length - 32)).take 16)
    let t := e.drop (e.length - 16)
    if sameBytes (ByteCoords.toBytes (tag s x)) t then some s else none

/-- `E` is 32 bytes longer than the secret. -/
theorem length_encode (s : List GF256) (x : GF2_128) : (encode s x).length = s.length + 32 := by
  simp [encode, ByteCoords.length_toBytes, GF2_128.width]

/-- **Round trip:** decoding a correctly encoded secret gives back the secret. -/
theorem decode_encode (s : List GF256) (x : GF2_128) : decode (encode s x) = some s := by
  have h16 : ∀ y : GF2_128, (ByteCoords.toBytes y).length = 16 :=
    fun y => (ByteCoords.length_toBytes y).trans GF2_128.width
  generalize hbx : ByteCoords.toBytes x = bx
  generalize hbt : ByteCoords.toBytes (tag s x) = bt
  have hx : bx.length = 16 := hbx ▸ h16 x
  have ht : bt.length = 16 := hbt ▸ h16 _
  have hE : encode s x = s ++ (bx ++ bt) := by simp [encode, hbx, hbt]
  have hlen : (s ++ (bx ++ bt)).length = s.length + 32 := by simp [hx, ht]
  have e1 : (s ++ (bx ++ bt)).take (s.length + 32 - 32) = s := by
    rw [show s.length + 32 - 32 = s.length by omega, List.take_left' rfl]
  have e2 : ((s ++ (bx ++ bt)).drop (s.length + 32 - 32)).take 16 = bx := by
    rw [show s.length + 32 - 32 = s.length by omega, List.drop_left' rfl, List.take_left' hx]
  have e3 : (s ++ (bx ++ bt)).drop (s.length + 32 - 16) = bt := by
    rw [show s.length + 32 - 16 = s.length + 16 by omega, List.drop_append,
      show s.length + 16 - s.length = 16 by omega, List.drop_left' hx,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hxx : ByteCoords.ofBytes bx = x := hbx ▸ ByteCoords.ofBytes_toBytes x
  simp only [decode, hE, hlen, show ¬ s.length + 32 < 32 by omega, ite_false, e1, e2, e3, hxx,
    hbt, (sameBytes_iff _ _).mpr rfl, ite_true]

end Amd
end QedShare
