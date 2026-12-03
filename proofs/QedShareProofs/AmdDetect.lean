import QedShareProofs.AmdBytes

/-!
# `amd_detect`: a forged change passes the AMD check for at most `D + 2` keys

A forger who cannot see the shared bytes `E = s ‖ x ‖ t` can still change them by
`E ↦ a·E + Δ` (each byte times the same `a ≠ 0`, plus a fixed offset `Δ`). With exactly `k`
shares this is all they can do (shown in a later step). `amd_detect` bounds their chance:

> For every secret `s`, every `a ≠ 0` and every offset `Δ` other than the identity change
> (`a = 1`, `Δ = 0`), at most `D + 2` of the `2¹²⁸` keys `x` make `decode (a·E + Δ)` succeed,
> where `D = chooseD ⌈|s| / 16⌉`.

Since `x` is uniformly random and independent of `(a, Δ)`, the forgery is caught except with
probability at most `(D + 2) / 2¹²⁸`. The proof turns "decode succeeds" into "`x` is a root of
`checkPoly`" (`AmdField.lean`) through the byte lemmas of `AmdBytes.lean`.
-/

namespace QedShare
namespace Amd

open Finset Shamir

/-- The forger's change: `E ↦ a·E + Δ`, byte by byte. -/
def forge (a : GF256) (Δ E : List GF256) : List GF256 :=
  List.zipWith (fun e δ => a * e + δ) E Δ

/-! ## Blocks -/

/-- The number of blocks is `⌈|s| / 16⌉`. -/
theorem length_blocks (s : List GF256) : (blocks s).length = (s.length + 15) / 16 := by
  simp [blocks]

/-- Block `i` is bytes `16i … 16i + 15` of `s`. -/
theorem getD_blocks (s : List GF256) (i : ℕ) (hi : i < (s.length + 15) / 16) :
    (blocks s).getD i 0 = ByteCoords.ofBytes ((s.drop (16 * i)).take 16) := by
  simp [blocks, List.getD_eq_getElem?_getD, hi]

/-- The blocks of a forged secret are the forged blocks. -/
theorem getD_blocks_forge (a : GF256) (s Δs : List GF256) (h : s.length = Δs.length) (i : ℕ)
    (hi : i < (s.length + 15) / 16) :
    (blocks (forge a Δs s)).getD i 0 = embed128 a * (blocks s).getD i 0 + (blocks Δs).getD i 0 := by
  have hl : (forge a Δs s).length = s.length := by simp [forge, h]
  rw [getD_blocks _ _ (by rw [hl]; exact hi), getD_blocks _ _ hi, getD_blocks _ _ (by rw [← h]; exact hi),
    forge, List.drop_zipWith, List.take_zipWith, ofBytes_lin]
  simp [h]

/-- If every block of `Δs` is `0`, every byte of `Δs` is `0`. -/
theorem eq_zero_of_blocks (Δs : List GF256)
    (h : ∀ i < (blocks Δs).length, (blocks Δs).getD i 0 = 0) : ∀ b ∈ Δs, b = 0 := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi : j / 16 < (Δs.length + 15) / 16 := by omega
  have h0 := h (j / 16) (by rw [length_blocks]; exact hi)
  rw [getD_blocks _ _ hi] at h0
  apply ofBytes_eq_zero _ (by simp) h0
  rw [List.mem_iff_getElem]
  refine ⟨j % 16, by simp; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega

/-! ## What a successful decode means -/

/-- If `decode E` succeeds, then `E = s ‖ x ‖ t` with `tag s x = t`. -/
theorem tag_of_decode_isSome (E : List GF256) (h : (decode E).isSome) :
    tag (E.take (E.length - 32)) (ByteCoords.ofBytes ((E.drop (E.length - 32)).take 16))
      = ByteCoords.ofBytes (E.drop (E.length - 16)) := by
  unfold decode at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · rename_i hs
      rw [← (sameBytes_iff _ _).mp hs, ByteCoords.ofBytes_toBytes]
    · simp at h

/-- `embed128 0 = 0`. -/
theorem embed128_zero : embed128 0 = 0 := rfl

/-! ## The theorem -/

-- The linter walks the whole elaborated proof term and runs out of recursion depth on it.
set_option linter.constructorNameAsVariable false in
/-- **AMD detection.** For every secret `s`, every `a ≠ 0` and every offset `Δ` (one byte per
byte of `E = s ‖ x ‖ t`) other than the identity change, at most `D + 2` keys `x` make the
forged `a·E + Δ` decode. -/
theorem amd_detect (s : List GF256) (a : GF256) (ha : a ≠ 0) (Δ : List GF256)
    (hΔ : Δ.length = s.length + 32) (hne : ¬ (a = 1 ∧ ∀ δ ∈ Δ, δ = 0)) :
    (univ.filter fun x : GF2_128 => (decode (forge a Δ (encode s x))).isSome).card
      ≤ chooseD ((s.length + 15) / 16) + 2 := by
  -- Names for the pieces.
  set L := s.length with hL
  set D := chooseD (blocks s).length with hDdef
  set A := embed128 a
  set Δs := Δ.take L
  set Δx := (Δ.drop L).take 16
  set Δt := Δ.drop (L + 16)
  have hΔs : Δs.length = L := by simp [Δs, hΔ]
  have hΔx : Δx.length = 16 := by simp [Δx, hΔ]
  have hΔt : Δt.length = 16 := by simp [Δt, hΔ]
  have hΔsplit : Δ = Δs ++ (Δx ++ Δt) := by
    simp only [Δs, Δx, Δt]
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h16 : ∀ y : GF2_128, (ByteCoords.toBytes y).length = 16 :=
    fun y => (ByteCoords.length_toBytes y).trans GF2_128.width
  have hspec := chooseD_spec (blocks s).length
  have hd : (blocks s).length = (L + 15) / 16 := length_blocks s
  -- The field-level change.
  set δx : GF2_128 := ByteCoords.ofBytes Δx
  set δt : GF2_128 := ByteCoords.ofBytes Δt
  set P := checkPoly D A δx δt (blocks s) (blocks Δs)
  -- Every key that passes is a root of P.
  have hsub : (univ.filter fun x : GF2_128 => (decode (forge a Δ (encode s x))).isSome)
      ⊆ univ.filter fun x : GF2_128 => P.eval x = 0 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hE : forge a Δ (encode s x)
        = forge a Δs s ++ (forge a Δx (ByteCoords.toBytes x)
          ++ forge a Δt (ByteCoords.toBytes (tag s x))) := by
      rw [hΔsplit, encode, List.append_assoc, forge, List.zipWith_append hΔs.symm,
        List.zipWith_append (by rw [h16, hΔx])]
      rfl
    have hlenF : ∀ (u v : List GF256), (forge a v u).length = min u.length v.length := by
      intro u v; simp [forge]
    have hl1 : (forge a Δs s).length = L := by rw [hlenF, hΔs, ← hL, min_self]
    have hl2 : (forge a Δx (ByteCoords.toBytes x)).length = 16 := by rw [hlenF, h16, hΔx]; simp
    have hl3 : (forge a Δt (ByteCoords.toBytes (tag s x))).length = 16 := by
      rw [hlenF, h16, hΔt]; simp
    have hlen : (forge a Δ (encode s x)).length = L + 32 := by
      rw [hE]; simp [hl1, hl2, hl3]
    have key := tag_of_decode_isSome _ hx
    rw [hlen, show L + 32 - 32 = L by omega, show L + 32 - 16 = L + 16 by omega, hE,
      List.take_left' hl1, List.drop_left' hl1, List.take_left' hl2, List.drop_append,
      hl1, show L + 16 - L = 16 by omega, List.drop_left' hl2,
      List.drop_eq_nil_of_le (by omega), List.nil_append] at key
    -- Read the forged key and tag in the field.
    have hx' : (ByteCoords.ofBytes (forge a Δx (ByteCoords.toBytes x)) : GF2_128) = A * x + δx := by
      rw [forge, ofBytes_lin _ _ _ (by rw [h16, hΔx]), ByteCoords.ofBytes_toBytes]
    have ht' : (ByteCoords.ofBytes (forge a Δt (ByteCoords.toBytes (tag s x))) : GF2_128)
        = A * tag s x + δt := by
      rw [forge, ofBytes_lin _ _ _ (by rw [h16, hΔt]), ByteCoords.ofBytes_toBytes]
    rw [hx', ht'] at key
    -- Expand both tags.
    have hlb : (blocks (forge a Δs s)).length = (blocks s).length := by
      rw [length_blocks, length_blocks, hl1]
    rw [tag_eq, tag_eq, hlb] at key
    have hsum : ∑ i ∈ range (blocks s).length,
          (blocks (forge a Δs s)).getD i 0 * (A * x + δx) ^ (i + 1)
        = ∑ i ∈ range (blocks s).length,
          (A * (blocks s).getD i 0 + (blocks Δs).getD i 0) * (A * x + δx) ^ (i + 1) :=
      Finset.sum_congr rfl fun i hi => by
        rw [getD_blocks_forge a s Δs hΔs.symm i (by rw [Finset.mem_range, hd] at hi; exact hi)]
    rw [hsum] at key
    rw [eval_checkPoly, sub_sub, sub_eq_zero, ← key]
  -- The hypotheses of `card_pass_le`.
  have hA0 : A ≠ 0 := fun h => ha (embed128_injective (h.trans embed128_zero.symm))
  have hA : A ^ (D + 1) = 1 → A = 1 := by
    intro h
    rw [← embed128_pow, ← embed128_one] at h
    have ha1 : a = 1 := pow_eq_one_of_gcd a ha (D + 1) hspec.2.1 (embed128_injective h)
    show embed128 a = 1
    rw [ha1]; rfl
  have hne' : ¬ (A = 1 ∧ δx = 0 ∧ (∀ i < (blocks s).length, (blocks Δs).getD i 0 = 0) ∧ δt = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    apply hne
    refine ⟨embed128_injective h1, ?_⟩
    rw [hΔsplit]
    intro δ hδ
    simp only [List.mem_append] at hδ
    rcases hδ with hδ | hδ | hδ
    · refine eq_zero_of_blocks Δs (fun i hi => h3 i ?_) δ hδ
      rw [length_blocks, hΔs] at hi; rw [hd]; exact hi
    · exact ofBytes_eq_zero Δx hΔx.le h2 δ hδ
    · exact ofBytes_eq_zero Δt hΔt.le h4 δ hδ
  calc _ ≤ (univ.filter fun x : GF2_128 => P.eval x = 0).card := Finset.card_le_card hsub
    _ ≤ D + 2 := card_pass_le D A δx δt (blocks s) (blocks Δs) hspec.2.2.1 hspec.1 hA0 hA hne'
    _ = chooseD ((s.length + 15) / 16) + 2 := by rw [hDdef, hd]

end Amd
end QedShare
