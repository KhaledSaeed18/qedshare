import QedShareProofs.AmdDetect
import QedShareProofs.Forgery
import QedShareProofs.SecrecyCard
import Mathlib.Data.List.GetD

/-!
# End to end: `combine_detects_forgery_whp`

`amd_detect` bounds how many keys let a change `E ↦ a·E + Δ` pass the tag check. This file shows
what `combine` actually computes when forgers take part, and counts over all randomness.

**Setting.** The tagged secret `E = encode s x` is split with randomness `r`. The forgers hold the
shares at the indices `T` (at most `k − 1` of them). The honest shares at the indices `H` (none in
`T`) are given to `combine` together with whatever shares the forgers produce from their view:
`adv (shares at T)`, any number of them, at any indices.

**The shift.** For each key `x`, the perfect-secrecy map `σₓ = shift T E₀ (encode s x)` (with a
fixed reference `E₀ = encode s 0`) is a bijection on randomness that keeps the shares at `T`. With
`g` the vanishing polynomial of `T` (`g(0) = 1`, `g = 0` on `T`), each honest share becomes
`g(h)·E + (a part that depends only on r)` (`shareAt_shift`). So, for fixed `r`, the forgers' view
and output are the same for every `x`, and the rebuilt bytes are `a·E + Δ` with `(a, Δ)` fixed
(`interpolateShares_affine`): `a = Σ_{h ∈ H} w_h·g(h)`.

**When `a ≠ 0`.**
* One honest share: `a = w_h·g(h)`, a product of nonzero factors (`coef_ne_zero_single`).
* Every forged index in `T`: `a = Σ_{all given z} w_z·g(z) = g(0) = 1`, because `g = 0` at the
  forged indices and Lagrange interpolation is exact (`coef_eq_one_of_mem`).

Otherwise `a = 0` is possible, and then no tag helps (README, "Forged shares": the gap).

**Counting.** For each `r`, at most `D + 2` keys `x` lead to an accepted wrong result
(`amd_detect`); summing over the valid `r` gives `combine_detects_forgery_whp`.
-/

namespace QedShare
namespace Shamir

open Finset Poly Amd

/-! ## Honest shares after the shift -/

/-- The part of the honest share at `h` that does not depend on the secret, after the shift:
byte `b` is `f₀(h) + g(h)·E₀[b]`, where `f₀ = E₀[b] :: r[b]` is the reference polynomial. -/
def offsetAt (T E0 : List GF256) (r : List Poly) (h : GF256) : List GF256 :=
  List.zipWith (fun e rb => eval (e :: rb) h + eval (vanishing T) h * e) E0 r

-- The case split leaves different `Option` lemmas unused in different cases.
set_option linter.unusedSimpArgs false in
/-- After the shift `σ = shift T E₀ E`, the share at `h` is `g(h)·E + offsetAt T E₀ r h`, byte by
byte. -/
theorem shareAt_shift (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (E0 E : List GF256) (r : List Poly)
    (h : GF256) :
    (shareAt E (shift T E0 E r) h).ys
      = List.zipWith (fun e c => eval (vanishing T) h * e + c) E (offsetAt T E0 r h) := by
  apply List.ext_getElem?
  intro b
  simp only [shareAt, shift, offsetAt, List.getElem?_zipWith]
  cases E[b]? <;> cases E0[b]? <;> cases r[b]? <;> simp only [Option.map₂, Option.bind, Option.map]
  rename_i e e0 rb
  simp only [Option.some.injEq, eval_cons, eval_add, eval_smul]
  rw [vanishing_eq_cons T hT, eval_cons]
  generalize eval (vanishingTail T) h = u
  generalize eval rb h = y
  ring_nf
  rw [CharTwo.two_eq_zero]
  ring

/-! ## What `combine` computes -/

/-- If `combine` accepts, it returns `interpolateShares`. -/
theorem combine_ok_eq {k : Nat} {shs : List Share} {v : List GF256}
    (h : combine k shs = .ok v) : v = interpolateShares shs := by
  unfold combine at h
  split_ifs at h
  exact (Except.ok.inj h).symm

/-- If `combine` accepts, no index is `0`. -/
theorem combine_ok_ne_zero {k : Nat} {shs : List Share} {v : List GF256}
    (h : combine k shs = .ok v) : ∀ sh ∈ shs, sh.x ≠ 0 := fun sh hsh h0 =>
  combine_rejects_zero_index k shs ⟨sh, hsh, h0⟩ v h

/-- **Linearity of the rebuild.** If byte `b` of share `i` is `cᵢ·E[b] + oᵢ[b]`, the rebuilt
bytes are `a·E + Δ`, with `a = Σ wᵢ·cᵢ` and `Δ[b] = Σ wᵢ·oᵢ[b]` (`w` the Lagrange weights at
`0`). -/
theorem interpolateShares_affine (S : List Share) (E cs : List GF256) (os : List (List GF256))
    (hc : cs.length = S.length) (ho : os.length = S.length)
    (hhead : (S.head?.map (·.ys.length)).getD 0 = E.length)
    (hS : ∀ i (hi : i < S.length), ∀ b < E.length,
      S[i].ys.getD b 0 = cs.getD i 0 * E.getD b 0 + (os.getD i []).getD b 0) :
    interpolateShares S
      = Amd.forge (dot (lagrangeWeights (S.map (·.x))) cs)
          ((List.range E.length).map fun b =>
            dot (lagrangeWeights (S.map (·.x))) (os.map (·.getD b 0))) E := by
  have hI : interpolateShares S = (List.range E.length).map fun b =>
      dot (lagrangeWeights (S.map (·.x))) (S.map fun sh => sh.ys.getD b 0) := by
    rw [interpolateShares, hhead]
  rw [hI, Amd.forge]
  generalize hws : lagrangeWeights (S.map (·.x)) = ws
  have hwl : ws.length = S.length := by rw [← hws]; simp [lagrangeWeights]
  apply List.ext_getElem?
  intro b
  simp only [List.getElem?_map, List.getElem?_zipWith]
  by_cases hb : b < E.length
  · rw [List.getElem?_range hb, List.getElem?_eq_getElem hb]
    simp only [Option.map_some, Option.some.injEq]
    rw [dot_eq_sum _ _ (by simp [hwl]), dot_eq_sum _ _ (by rw [hwl, hc]),
      dot_eq_sum _ _ (by simp [hwl, ho]), Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < S.length := by rw [← hwl]; exact Finset.mem_range.mp hi
    rw [getD_of_lt (S.map _) i (by simpa using hi'), List.getElem_map, hS i hi' b hb,
      getD_of_lt (os.map _) i (by simpa [ho] using hi'), List.getElem_map, ← getD_of_lt os i (by rw [ho]; exact hi') [], getD_of_lt E b hb]
    ring
  · rw [List.getElem?_eq_none (by simpa using hb), List.getElem?_eq_none (by simpa using hb)]
    simp

/-- Byte `b` of `zipWith f l l'` is `f` of the two bytes `b`. -/
theorem getD_zipWith_of_lt (f : GF256 → GF256 → GF256) (l l' : List GF256) (b : Nat)
    (h1 : b < l.length) (h2 : b < l'.length) :
    (List.zipWith f l l').getD b 0 = f (l.getD b 0) (l'.getD b 0) := by
  rw [getD_of_lt _ _ (by simp [h1, h2]), getD_of_lt _ _ h1, getD_of_lt _ _ h2,
    List.getElem_zipWith]

/-- Entry `i` of a mapped list, with any default. -/
theorem getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (i : Nat) (h : i < l.length)
    (d : β) : (l.map f).getD i d = f l[i] := by
  rw [getD_of_lt _ _ (by simpa using h), List.getElem_map]

/-- **The rebuild with honest shares at `H` (after the shift) and any other shares `F`** is
`a·E + Δ`, where `a` and `Δ` depend on `r`, `H` and `F` but not on `E`. -/
theorem rebuild_eq (T H : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (hH : H ≠ []) (E0 E : List GF256)
    (hE : E0.length = E.length) (r : List Poly) (hr : r.length = E.length) (F : List Share) :
    interpolateShares (H.map (shareAt E (shift T E0 E r)) ++ F)
      = Amd.forge (dot (lagrangeWeights (H ++ F.map (·.x)))
            (H.map (eval (vanishing T)) ++ F.map fun _ => 0))
          ((List.range E.length).map fun b => dot (lagrangeWeights (H ++ F.map (·.x)))
            ((H.map (offsetAt T E0 r) ++ F.map (·.ys)).map (·.getD b 0))) E := by
  have hx : (H.map (shareAt E (shift T E0 E r)) ++ F).map (·.x) = H ++ F.map (·.x) := by
    simp [List.map_append, List.map_map, Function.comp_def, shareAt]
  have hoff : ∀ h, (offsetAt T E0 r h).length = E.length := by
    intro h; simp [offsetAt, hE, hr]
  rw [← hx]
  apply interpolateShares_affine
  · simp
  · simp
  · obtain ⟨h0, Ht, rfl⟩ := List.exists_cons_of_ne_nil hH
    simp [shareAt, length_shift, hE, hr]
  · intro i hi b hb
    by_cases hiH : i < H.length
    · have hiH' : i < (H.map (shareAt E (shift T E0 E r))).length := by simpa using hiH
      rw [List.getElem_append_left hiH', List.getElem_map, shareAt_shift T hT,
        getD_zipWith_of_lt _ _ _ _ hb (by rw [hoff]; exact hb),
        List.getD_append _ _ _ _ (by simpa using hiH), getD_map_of_lt _ _ _ hiH,
        List.getD_append _ _ _ _ (by simpa using hiH), getD_map_of_lt _ _ _ hiH]
    · obtain ⟨j, rfl⟩ : ∃ j, i = H.length + j := ⟨i - H.length, by omega⟩
      have hj : j < F.length := by simp at hi; omega
      have e1 : (H.map (shareAt E (shift T E0 E r)) ++ F)[H.length + j] = F[j] := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [e1, List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      rw [getD_map_of_lt _ _ _ hj, getD_map_of_lt _ _ _ hj, zero_mul, zero_add]

/-! ## When `a ≠ 0` -/

/-- In GF(2⁸), `x ≠ y` means `x + y ≠ 0`. -/
theorem add_ne_zero_of_ne {x y : GF256} (h : x ≠ y) : x + y ≠ 0 := fun hs =>
  h (by simpa [CharTwo.neg_eq] using add_eq_zero_iff_eq_neg.mp hs)

/-- The Lagrange weight at `0` of the first point is nonzero (points distinct and nonzero). -/
theorem weight_zero_ne_zero (xs : List GF256) (hnd : xs.Nodup) (h0 : ∀ z ∈ xs, z ≠ 0) :
    weight xs 0 ≠ 0 := by
  rw [weight, prodList_map_range, Finset.prod_ne_zero_iff]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  split_ifs with hj0
  · exact one_ne_zero
  · have hpos : 0 < xs.length := by omega
    rw [getD_of_lt _ _ hj', getD_of_lt _ _ hpos]
    refine mul_ne_zero (h0 _ (List.getElem_mem _)) ?_
    show (xs[j] + xs[0])⁻¹ ≠ 0
    refine inv_ne_zero (add_ne_zero_of_ne fun he => hj0 ?_)
    exact (hnd.getElem_inj_iff).mp he

/-- The vanishing polynomial of `T` is nonzero outside `T`. -/
theorem eval_vanishing_ne_zero (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (h : GF256)
    (hh : h ∉ T) : eval (vanishing T) h ≠ 0 := by
  induction T with
  | nil => simp [vanishing]
  | cons t ts ih =>
    have ht : t ≠ 0 := hT t List.mem_cons_self
    rw [vanishing, eval_mul, eval_factor]
    refine mul_ne_zero ?_ (ih (fun u hu => hT u (List.mem_cons_of_mem t hu))
      (fun hm => hh (List.mem_cons_of_mem t hm)))
    intro h1
    have e1 : h * t⁻¹ = 1 := by
      have := add_eq_zero_iff_eq_neg.mp h1
      rw [CharTwo.neg_eq] at this
      exact this.symm
    exact hh ((mul_inv_eq_one₀ ht).mp e1 ▸ List.mem_cons_self)

/-- `dot` of a cons. -/
theorem dot_cons (w c : GF256) (ws cs : List GF256) :
    dot (w :: ws) (c :: cs) = w * c + dot ws cs := rfl

/-- `dot` with all-zero values is `0`. -/
theorem dot_zeros (ws cs : List GF256) (h : ∀ c ∈ cs, c = 0) : dot ws cs = 0 := by
  induction ws generalizing cs with
  | nil => rfl
  | cons w ws ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [dot_cons, h c List.mem_cons_self, mul_zero, zero_add]
      exact ih cs fun d hd => h d (List.mem_cons_of_mem c hd)

/-- **One honest share:** `a = w₀·c` with both factors nonzero. -/
theorem coef_ne_zero_single (h : GF256) (zs : List GF256) (hnd : (h :: zs).Nodup)
    (h0 : ∀ z ∈ h :: zs, z ≠ 0) (c : GF256) (hc : c ≠ 0) (zeros : List GF256)
    (hz : ∀ z ∈ zeros, z = 0) : dot (lagrangeWeights (h :: zs)) (c :: zeros) ≠ 0 := by
  have hw : lagrangeWeights (h :: zs)
      = weight (h :: zs) 0 :: (List.range zs.length).map fun j => weight (h :: zs) (j + 1) := by
    rw [lagrangeWeights, List.length_cons, List.range_succ_eq_map]
    simp
  rw [hw, dot_cons, dot_zeros _ _ hz, add_zero]
  exact mul_ne_zero (weight_zero_ne_zero _ hnd h0) hc

/-- **Forged indices inside `T`:** `Σ_z w_z·g(z) = g(0) = 1` over all given indices. -/
theorem coef_eq_one (T xs : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (hnd : xs.Nodup)
    (hlen : T.length + 1 ≤ xs.length) :
    dot (lagrangeWeights xs) (xs.map (eval (vanishing T))) = 1 := by
  have := interpolate_correct (vanishing T) xs hnd (by rw [length_vanishing]; exact hlen)
  rw [interpolateAtZero] at this
  rw [this, (eval_vanishing T hT).1]

/-! ## Counting -/

-- The linter walks the whole elaborated proof term and runs out of recursion depth on it.
set_option linter.constructorNameAsVariable false in
/-- **End to end: forgery detection with high probability.** Take any secret `s`, forgers who
hold the shares at the indices `T` (at most `k − 1`, nonzero) and turn them into any shares
`adv (shares at T)`, and honest shares at the indices `H` (at least one, none in `T`), all given
to `combine` together (honest ones first, in any number). Count the random choices
`(x, r)` (the AMD key and valid split randomness for `E = encode s x`) for which `combine`
accepts and the rebuilt bytes pass the tag check but differ from `E` (in particular, every case
where a wrong secret comes out). If only one honest share is given, or every forged share uses an
index in `T`, that count is at most `(D + 2)` times the number of valid `r`. With `x` uniform over
the `2¹²⁸` keys and `r` uniform, the probability is at most `(D + 2) / 2¹²⁸`. -/
theorem combine_detects_forgery_whp (p : Params) (s : List GF256) (T H : List GF256)
    (hT : ∀ t ∈ T, t ≠ 0) (hTk : T.length ≤ p.k - 1) (hH : H ≠ []) (hHT : ∀ h ∈ H, h ∉ T)
    (adv : List Share → List Share)
    (hcase : H.length = 1 ∨ ∀ v, ∀ sh ∈ adv v, sh.x ∈ T) :
    {ω : GF2_128 × List Poly | ValidRand p (s.length + 32) ω.2 ∧
        ∃ E', combine p.k (H.map (shareAt (encode s ω.1) ω.2)
            ++ adv (T.map (shareAt (encode s ω.1) ω.2))) = .ok E' ∧
          (decode E').isSome ∧ E' ≠ encode s ω.1}.ncard
      ≤ (chooseD ((s.length + 15) / 16) + 2) * {r | ValidRand p (s.length + 32) r}.ncard := by
  classical
  set N := s.length + 32 with hN
  set E0 := encode s 0 with hE0def
  have hEl : ∀ x, (encode s x).length = N := fun x => length_encode s x
  have hE0 : E0.length = N := hEl 0
  have hs : ∀ x, E0.length = (encode s x).length := fun x => by rw [hE0, hEl]
  set D := chooseD ((s.length + 15) / 16)
  -- The randomness for key `x`, seen from the reference `E₀`.
  let σ : GF2_128 → List Poly → List Poly := fun x r => shift T E0 (encode s x) r
  let bad : GF2_128 → List Poly → Prop := fun x r =>
    ∃ E', combine p.k (H.map (shareAt (encode s x) r) ++ adv (T.map (shareAt (encode s x) r)))
      = .ok E' ∧ (decode E').isSome ∧ E' ≠ encode s x
  have hvalid : ∀ x r, ValidRand p N r → ValidRand p N (σ x r) := by
    intro x r hr
    have := shift_valid p T hTk E0 (encode s x) (hs x) r (hE0 ▸ hr)
    rwa [hE0] at this
  have hinv : ∀ x r, ValidRand p N r → σ x (σ x r) = r := fun x r hr =>
    shift_shift p T hTk E0 (encode s x) r (hE0 ▸ hr) (hs x)
  -- Step 1: re-parametrize by `(x, r) ↦ (x, σₓ r)`.
  have hstep1 : {ω : GF2_128 × List Poly | ValidRand p N ω.2 ∧ bad ω.1 ω.2}.ncard
      = {ω : GF2_128 × List Poly | ValidRand p N ω.2 ∧ bad ω.1 (σ ω.1 ω.2)}.ncard := by
    symm
    refine Set.ncard_congr (fun ω _ => (ω.1, σ ω.1 ω.2)) ?_ ?_ ?_
    · rintro ⟨x, r⟩ ⟨hr, hb⟩
      exact ⟨hvalid x r hr, hb⟩
    · rintro ⟨x, r⟩ ⟨x', r'⟩ ⟨hr, -⟩ ⟨hr', -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [← hinv x r hr, he, hinv x r' hr']
    · rintro ⟨x, r⟩ ⟨hr, hb⟩
      refine ⟨(x, σ x r), ⟨hvalid x r hr, ?_⟩, ?_⟩
      · show bad x (σ x (σ x r))
        rw [hinv x r hr]; exact hb
      · simp only [hinv x r hr]
  -- Step 2: for fixed `r`, the forgers' shares and the change `(a, Δ)` do not depend on `x`.
  let F : List Poly → List Share := fun r => adv (T.map (shareAt E0 r))
  let a : List Poly → GF256 := fun r => dot (lagrangeWeights (H ++ (F r).map (·.x)))
    (H.map (eval (vanishing T)) ++ (F r).map fun _ => 0)
  let Δ : List Poly → List GF256 := fun r => (List.range N).map fun b =>
    dot (lagrangeWeights (H ++ (F r).map (·.x)))
      ((H.map (offsetAt T E0 r) ++ (F r).map (·.ys)).map (·.getD b 0))
  have hview : ∀ x r, T.map (shareAt (encode s x) (σ x r)) = T.map (shareAt E0 r) :=
    fun x r => (view_shift T hT E0 (encode s x) (hs x) r).symm
  have hrebuild : ∀ x r, ValidRand p N r → ∀ E',
      combine p.k (H.map (shareAt (encode s x) (σ x r))
        ++ adv (T.map (shareAt (encode s x) (σ x r)))) = .ok E' →
      E' = Amd.forge (a r) (Δ r) (encode s x) := by
    intro x r hr E' hc
    rw [combine_ok_eq hc, hview, rebuild_eq T H hT hH E0 (encode s x) (hs x) r
      (by rw [hr.1, hEl])]
    simp only [hEl, a, Δ, F]
  -- Step 3: for each valid `r`, at most `D + 2` keys are bad.
  have hper : ∀ r, ValidRand p N r → (univ.filter fun x => bad x (σ x r)).card ≤ D + 2 := by
    intro r hr
    by_cases hex : ∃ x0, bad x0 (σ x0 r)
    swap
    · rw [Finset.card_eq_zero.mpr]
      · exact Nat.zero_le _
      · exact Finset.filter_eq_empty_iff.mpr fun x _ hx => hex ⟨x, hx⟩
    obtain ⟨x0, E', hc0, -, hne0⟩ := hex
    obtain ⟨hk0, hnd0, -, -⟩ := combine_ok_facts hc0
    have hz0 := combine_ok_ne_zero hc0
    have hxs : (H.map (shareAt (encode s x0) (σ x0 r)) ++ adv (T.map (shareAt (encode s x0) (σ x0 r)))).map (·.x)
        = H ++ (F r).map (·.x) := by
      rw [hview]; simp [List.map_append, List.map_map, Function.comp_def, shareAt, F]
    rw [hxs] at hnd0
    have hz : ∀ z ∈ H ++ (F r).map (·.x), z ≠ 0 := by
      rw [← hxs]; intro z hz
      obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hz
      exact hz0 sh hsh
    have hlen0 : p.k ≤ (H ++ (F r).map (·.x)).length := by
      rw [← hxs, List.length_map]; exact hk0
    have ha : a r ≠ 0 := by
      rcases hcase with h1 | hin
      · obtain ⟨h, rfl⟩ : ∃ h, H = [h] := by
          match H, h1 with
          | [h], _ => exact ⟨h, rfl⟩
        exact coef_ne_zero_single h _ hnd0 hz _
          (eval_vanishing_ne_zero T hT h (hHT h List.mem_cons_self)) _ (by simp)
      · have hcs : H.map (eval (vanishing T)) ++ (F r).map (fun _ => (0 : GF256))
            = (H ++ (F r).map (·.x)).map (eval (vanishing T)) := by
          rw [List.map_append, List.map_map]
          congr 1
          refine List.map_congr_left fun sh hsh => ?_
          exact ((eval_vanishing T hT).2 _ (hin _ sh hsh)).symm
        show dot _ _ ≠ 0
        rw [hcs, coef_eq_one T _ hT hnd0 (by have := p.hk; omega)]
        exact one_ne_zero
    have hΔ : (Δ r).length = s.length + 32 := by simp [Δ, N]
    have hid : ¬ (a r = 1 ∧ ∀ δ ∈ Δ r, δ = 0) := by
      rintro ⟨h1, h0⟩
      apply hne0
      rw [hrebuild x0 r hr E' hc0, h1]
      apply List.ext_getElem
      · simp [Amd.forge, hΔ, hEl, hN]
      · intro i h1' h2'
        simp only [Amd.forge, List.getElem_zipWith, one_mul]
        rw [h0 _ (List.getElem_mem _), add_zero]
    calc (univ.filter fun x => bad x (σ x r)).card
        ≤ (univ.filter fun x : GF2_128 =>
            (decode (Amd.forge (a r) (Δ r) (encode s x))).isSome).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨E', hc, hd, -⟩ := hx
          rwa [← hrebuild x r hr E' hc]
      _ ≤ D + 2 := amd_detect s (a r) ha (Δ r) hΔ hid
  -- Step 4: sum over the valid `r`.
  have hfin := validRand_finite p N
  set R := hfin.toFinset
  have hsub : {ω : GF2_128 × List Poly | ValidRand p N ω.2 ∧ bad ω.1 (σ ω.1 ω.2)}
      ⊆ ↑(R.biUnion fun r => (univ.filter fun x => bad x (σ x r)).image fun x => (x, r)) := by
    rintro ⟨x, r⟩ ⟨hr, hb⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, R]
    exact ⟨r, hr, x, hb, rfl⟩
  calc _ = {ω : GF2_128 × List Poly | ValidRand p N ω.2 ∧ bad ω.1 (σ ω.1 ω.2)}.ncard := hstep1
    _ ≤ (R.biUnion fun r => (univ.filter fun x => bad x (σ x r)).image fun x => (x, r)).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ ∑ r ∈ R, ((univ.filter fun x => bad x (σ x r)).image fun x => (x, r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ R, (D + 2) := by
        refine Finset.sum_le_sum fun r hr => (Finset.card_image_le).trans (hper r ?_)
        simpa [R] using hr
    _ = (D + 2) * {r | ValidRand p N r}.ncard := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin, mul_comm]

end Shamir
end QedShare
