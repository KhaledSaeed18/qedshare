import QedShare.Encoding.Amd

/-!
# Share tokens (share format `qs3`, ADR 0010)

The AMD tag (`Amd.lean`) checks the rebuilt bytes. That is not enough with exactly `k` shares:
forgers who hold `k − 1` shares can hand in a share under a new index chosen so that the honest
shares cancel out, and then the rebuilt bytes do not depend on the secret at all
([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)). So each
share is also checked **on its own**:

* `split` draws a random polynomial `G(y) = g₀ + g₁·y + ⋯ + g_{k−1}·y^{k−1}` over GF(2¹²⁸) and
  shares `E = encode (s ‖ G) x` (the AMD encoding of the secret followed by the 16-byte
  coefficients of `G`).
* Share `i` carries the token `G(i)` (16 bytes), which is **not** interpolated.
* `decode` checks the AMD tag, reads `G'` from the rebuilt bytes, and checks `G'(i)` against the
  token of every given share.

Forgers holding `k − 1` shares know `G` at `k − 1` points, so `G(z)` at any other index is
uniformly random to them. Whatever they do, either an honest token or a forged one has to be
guessed, or they only use indices they hold, and then the AMD tag catches the change. The proof
is `combine_detects_forgery_whp` in `proofs/`.
-/

namespace QedShare
namespace Token

open Shamir

/-- `G(z)` by Horner's rule; `G` lists the coefficients from `g₀` up. -/
def evalAt (G : List GF2_128) (z : GF2_128) : GF2_128 :=
  G.foldr (fun c acc => c + z * acc) 0

/-- The token of the share at index `i`: `G(i)`, with `i` read in GF(2¹²⁸). -/
def tokenAt (G : List GF2_128) (i : GF256) : GF2_128 := evalAt G (embed128 i)

/-- The coefficients of `G` as bytes, 16 per coefficient. -/
def coeffBytes (G : List GF2_128) : List GF256 := G.flatMap ByteCoords.toBytes

/-- Read `k` coefficients from bytes (16 each). -/
def coeffsOf (k : Nat) (bs : List GF256) : List GF2_128 :=
  (List.range k).map fun j => ByteCoords.ofBytes ((bs.drop (16 * j)).take 16)

/-- The bytes that get split: `Amd.encode (s ‖ G) x`. -/
def encode (s : List GF256) (G : List GF2_128) (x : GF2_128) : List GF256 :=
  Amd.encode (s ++ coeffBytes G) x

/-- Do all tokens match `G`? Every comparison is made (no early exit), each in constant time. -/
def tokensOk (G : List GF2_128) (toks : List (GF256 × List GF256)) : Bool :=
  toks.foldl (fun ok p => sameBytes (ByteCoords.toBytes (tokenAt G p.1)) p.2 && ok) true

/-- Check the rebuilt bytes `e` of a threshold-`k` split against the given `(index, token)`
pairs: the AMD tag must pass, and every token must match the `G` read from `e`. Returns the
secret, or `none`. -/
def decode (k : Nat) (e : List GF256) (toks : List (GF256 × List GF256)) :
    Option (List GF256) :=
  match Amd.decode e with
  | none => none
  | some m =>
    if m.length < 16 * k then none
    else
      let G := coeffsOf k (m.drop (m.length - 16 * k))
      if tokensOk G toks then some (m.take (m.length - 16 * k)) else none

/-- `combine` followed by `decode`: shares with their tokens in, the secret out (or `none`). -/
def recover (k : Nat) (shares : List (Share × List GF256)) : Option (List GF256) :=
  match combine k (shares.map (·.1)) with
  | .ok e => decode k e (shares.map fun p => (p.1.x, p.2))
  | .error _ => none

/-- The tokens of the shares at `xs`. -/
def tokens (G : List GF2_128) (xs : List GF256) : List (List GF256) :=
  xs.map fun i => ByteCoords.toBytes (tokenAt G i)

/-! ## Round trip -/

/-- `coeffBytes` has 16 bytes per coefficient. -/
theorem length_coeffBytes (G : List GF2_128) : (coeffBytes G).length = 16 * G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [coeffBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, ByteCoords.length_toBytes, GF2_128.width]
    omega

/-- Reading back the coefficients of `G` gives `G`. -/
theorem coeffsOf_coeffBytes (G : List GF2_128) : coeffsOf G.length (coeffBytes G) = G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have h16 : (ByteCoords.toBytes g).length = 16 := (ByteCoords.length_toBytes g).trans GF2_128.width
    simp only [coeffsOf, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.mul_zero, List.drop_zero, coeffBytes, List.flatMap_cons] at ih ⊢
    rw [List.take_left' h16, ByteCoords.ofBytes_toBytes]
    congr 1

/-- Matching tokens pass the check. -/
theorem tokensOk_tokens (G : List GF2_128) (xs : List GF256) :
    tokensOk G (xs.zip (tokens G xs)) = true := by
  suffices h : ∀ b, (xs.zip (tokens G xs)).foldl
      (fun ok p => sameBytes (ByteCoords.toBytes (tokenAt G p.1)) p.2 && ok) b = b by
    exact h true
  induction xs with
  | nil => intro b; rfl
  | cons i xs ih =>
    intro b
    simp only [tokens, List.map_cons, List.zip_cons_cons, List.foldl_cons] at ih ⊢
    rw [ih, (sameBytes_iff _ _).mpr rfl, Bool.true_and]

/-- **Round trip.** Rebuilt bytes of a correct encoding, with the right tokens, decode to the
secret. -/
theorem decode_encode (s : List GF256) (G : List GF2_128) (x : GF2_128) (xs : List GF256) :
    decode G.length (encode s G x) (xs.zip (tokens G xs)) = some s := by
  have hl := length_coeffBytes G
  simp only [decode, encode, Amd.decode_encode, List.length_append, hl,
    show ¬ s.length + 16 * G.length < 16 * G.length by omega, ite_false]
  rw [show s.length + 16 * G.length - 16 * G.length = s.length by omega,
    List.drop_left' rfl, List.take_left' rfl, coeffsOf_coeffBytes, tokensOk_tokens]
  rfl

end Token
end QedShare
