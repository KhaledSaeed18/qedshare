/-!
# Packing bytes into 11-bit word numbers

A word share writes its bytes as BIP-39 words, and each word carries 11 bits. `pack` turns bytes
into numbers `0 … 2047` (one per word): the bytes' bits, most significant first, cut into groups
of 11, the last group padded with zero bits. `unpack n` reverses it and keeps the first `n` bytes.

Proven here:
* `unpack_pack`: `unpack bs.length (pack bs) = bs`, for every byte list;
* `pack_lt`: every number `pack` produces is below 2048, so it names a word;
* `length_pack`: `pack` produces `⌈8·n / 11⌉` numbers for `n` bytes.

Everything is plain lists: word shares are short (at most a few hundred bytes), so clarity wins
over speed here.
-/

namespace QedShare
namespace Bits

/-! ## Bit lists ⇄ numbers -/

/-- The number written by a list of bits, most significant bit first. -/
def natOfBits : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat * 2 ^ l.length + natOfBits l

/-- The lowest `k` bits of `v`, most significant first. -/
def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, v => (v / 2 ^ k % 2 == 1) :: bitsOfNat k (v % 2 ^ k)

/-- `bitsOfNat k v` has exactly `k` bits. -/
theorem length_bitsOfNat (k v : Nat) : (bitsOfNat k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [bitsOfNat, ih]

/-- A list of `m` bits writes a number below `2 ^ m`. -/
theorem natOfBits_lt (l : List Bool) : natOfBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [natOfBits]
  | cons b l ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Writing bits as a number and reading the same number of bits back gives the bits. -/
theorem bitsOfNat_natOfBits (l : List Bool) : bitsOfNat l.length (natOfBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hr := natOfBits_lt l
    have hp : 0 < 2 ^ l.length := Nat.two_pow_pos _
    simp only [List.length_cons, bitsOfNat, natOfBits]
    have hdiv : (b.toNat * 2 ^ l.length + natOfBits l) / 2 ^ l.length = b.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hmod : (b.toNat * 2 ^ l.length + natOfBits l) % 2 ^ l.length = natOfBits l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [hdiv, hmod, ih]
    cases b <;> rfl

/-! ## Bytes ⇄ bits -/

/-- The 8 bits of a byte, most significant first. -/
def bitsOfByte (b : UInt8) : List Bool := bitsOfNat 8 b.toNat

/-- The byte written by (the number of) a list of bits. -/
def byteOfBits (l : List Bool) : UInt8 := (natOfBits l).toUInt8

/-- A byte has 8 bits. -/
theorem length_bitsOfByte (b : UInt8) : (bitsOfByte b).length = 8 := length_bitsOfNat 8 _

/-- Reading back the 8 bits of a byte gives the byte (checked for all 256 bytes). -/
theorem byteOfBits_bitsOfByte (b : UInt8) : byteOfBits (bitsOfByte b) = b := by
  revert b; decide

/-- All bits of a list of bytes, most significant bit of the first byte first. -/
def bitsOfBytes (bs : List UInt8) : List Bool := bs.flatMap bitsOfByte

/-- Bytes from bits, 8 at a time; fewer than 8 leftover bits are dropped. -/
def bytesOfBits (l : List Bool) : List UInt8 :=
  if 8 ≤ l.length then byteOfBits (l.take 8) :: bytesOfBits (l.drop 8) else []
termination_by l.length
decreasing_by simp; omega

/-- Reading the 8 bits of a byte, followed by more bits, gives the byte first. -/
theorem bytesOfBits_cons (b : UInt8) (rest : List Bool) :
    bytesOfBits (bitsOfByte b ++ rest) = b :: bytesOfBits rest := by
  have h8 := length_bitsOfByte b
  have hlen : 8 ≤ (bitsOfByte b ++ rest).length := by simp; omega
  rw [bytesOfBits, ite_eq_left_of_eq_true _ _ (eq_true hlen), List.take_left' h8, List.drop_left' h8,
    byteOfBits_bitsOfByte]

/-- The bytes' bits, followed by anything, read back as bytes start with the bytes. -/
theorem bytesOfBits_bitsOfBytes_append (bs : List UInt8) (rest : List Bool) :
    bytesOfBits (bitsOfBytes bs ++ rest) = bs ++ bytesOfBits rest := by
  induction bs with
  | nil => simp [bitsOfBytes]
  | cons b bs ih =>
    simp only [bitsOfBytes, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [bytesOfBits_cons, ih, List.cons_append]

/-- `n` bytes have `8 · n` bits. -/
theorem length_bitsOfBytes (bs : List UInt8) : (bitsOfBytes bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsOfBytes, List.flatMap_cons, List.length_append, length_bitsOfByte,
      List.length_cons] at ih ⊢
    rw [ih]; omega

/-! ## Bits ⇄ 11-bit word numbers -/

/-- Pad a list of at most 11 bits with zero bits to exactly 11. -/
def pad11 (l : List Bool) : List Bool := l ++ List.replicate (11 - l.length) false

/-- Cut bits into groups of 11 (the last one padded with zeros) and read each group as a number. -/
def group11 (l : List Bool) : List Nat :=
  if l = [] then [] else natOfBits (pad11 (l.take 11)) :: group11 (l.drop 11)
termination_by l.length
decreasing_by
  have : l.length ≠ 0 := by simpa using ‹¬l = []›
  simp; omega

/-- The 11 bits of each number, one after the other. -/
def ungroup11 (ns : List Nat) : List Bool := ns.flatMap (bitsOfNat 11)

/-- Padding the first 11 bits (or fewer) always gives exactly 11 bits. -/
theorem length_pad11_take (l : List Bool) : (pad11 (l.take 11)).length = 11 := by
  simp [pad11]; omega

/-- Grouping and ungrouping gives back the bits, followed by some padding. -/
theorem ungroup11_group11 (l : List Bool) : ∃ pad, ungroup11 (group11 l) = l ++ pad := by
  induction l using group11.induct with
  | case1 => exact ⟨[], by simp [group11, ungroup11]⟩
  | case2 l hne ih =>
    obtain ⟨pad, hpad⟩ := ih
    rw [group11, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    simp only [ungroup11, List.flatMap_cons] at hpad ⊢
    rw [hpad]
    have hb : bitsOfNat 11 (natOfBits (pad11 (l.take 11))) = pad11 (l.take 11) := by
      have := bitsOfNat_natOfBits (pad11 (l.take 11))
      rwa [length_pad11_take] at this
    rw [hb]
    by_cases hlen : 11 ≤ l.length
    · refine ⟨pad, ?_⟩
      have : 11 - (l.take 11).length = 0 := by simp; omega
      simp only [pad11, this, List.replicate_zero, List.append_nil]
      rw [← List.append_assoc, List.take_append_drop]
    · refine ⟨List.replicate (11 - l.length) false ++ pad, ?_⟩
      have ht : l.take 11 = l := List.take_of_length_le (by omega)
      have hd : l.drop 11 = [] := List.drop_of_length_le (by omega)
      simp [pad11, ht, hd]

/-- Every number made by `group11` is below `2 ^ 11 = 2048`. -/
theorem group11_lt (l : List Bool) : ∀ n ∈ group11 l, n < 2048 := by
  induction l using group11.induct with
  | case1 => simp [group11]
  | case2 l hne ih =>
    rw [group11, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · have := natOfBits_lt (pad11 (l.take 11))
      rw [length_pad11_take] at this
      simpa using this
    · exact ih n hn

/-- `group11` makes `⌈m / 11⌉` numbers from `m` bits. -/
theorem length_group11 (l : List Bool) : (group11 l).length = (l.length + 10) / 11 := by
  induction l using group11.induct with
  | case1 => simp [group11]
  | case2 l hne ih =>
    rw [group11, ite_eq_right_of_eq_false _ _ (eq_false hne), List.length_cons, ih, List.length_drop]
    have : l.length ≠ 0 := by simpa using hne
    omega

/-! ## Bytes ⇄ word numbers -/

/-- Bytes as word numbers (11 bits each, last one padded with zero bits). -/
def pack (bs : List UInt8) : List Nat := group11 (bitsOfBytes bs)

/-- Word numbers back to bytes, keeping the first `n` bytes. -/
def unpack (n : Nat) (ns : List Nat) : List UInt8 := (bytesOfBits (ungroup11 ns)).take n

/-- **Round trip.** Unpacking the packed bytes (knowing how many there were) gives the bytes. -/
theorem unpack_pack (bs : List UInt8) : unpack bs.length (pack bs) = bs := by
  obtain ⟨pad, hpad⟩ := ungroup11_group11 (bitsOfBytes bs)
  simp [unpack, pack, hpad, bytesOfBits_bitsOfBytes_append]

/-- Every packed number is below 2048, so it names a word of the BIP-39 list. -/
theorem pack_lt (bs : List UInt8) : ∀ n ∈ pack bs, n < 2048 := group11_lt _

/-- `n` bytes pack into `⌈8·n / 11⌉` words. -/
theorem length_pack (bs : List UInt8) : (pack bs).length = (8 * bs.length + 10) / 11 := by
  rw [pack, length_group11, length_bitsOfBytes]

/-- Unpacking at least as many bytes as were packed gives the packed bytes, then possibly more
(the padding bits can form one extra byte). -/
theorem unpack_pack_append (bs : List UInt8) (m : Nat) (hm : bs.length ≤ m) :
    ∃ extra, unpack m (pack bs) = bs ++ extra := by
  obtain ⟨pad, hpad⟩ := ungroup11_group11 (bitsOfBytes bs)
  refine ⟨(bytesOfBits pad).take (m - bs.length), ?_⟩
  simp only [unpack, pack, hpad, bytesOfBits_bitsOfBytes_append, List.take_append, 
    List.take_of_length_le hm]

end Bits
end QedShare
