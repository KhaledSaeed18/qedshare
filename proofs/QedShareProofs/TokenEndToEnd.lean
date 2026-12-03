import QedShareProofs.AmdEndToEnd
import Mathlib.Data.Set.Finite.List

/-!
# End to end with share tokens (`qs3`): `combine_detects_forgery_tok`, `perfect_secrecy_tok`

`combine_detects_forgery_whp` (for `qs2`) needs a case condition: forgers holding `k − 1` shares
can pick a new index that cancels the honest shares (`a = 0`), and then no tag inside the secret
helps. `qs3` adds a random token polynomial `G` (`k` coefficients in GF(2¹²⁸)), shared with the
secret as `E = s ‖ G ‖ x ‖ t`, and gives share `i` the token `G(i)`; `combine` checks every
given share's token against the `G` it rebuilt.

**Setting.** As for `qs2`, plus the tokens: the forgers see the shares at `T` with their tokens
and hand in any shares with any tokens. We count the random `(x, G, r)` for which `combine`
accepts and the rebuilt bytes, tag and tokens all pass, but differ from `E`.

**Proof.** Re-parametrize `r` by the perfect-secrecy shift towards a fixed reference `E₀`, so
that for fixed `r` the forgers see `V r G`: shares that do not depend on `x` or `G`, and the
tokens `G(T)`. Their output, and with it the change `E ↦ a·E + Δ`, depends only on `r` and
`G(T)`. The rebuilt token polynomial is `a·G + D`, with `D` read from `Δ`
(`tokens_of_decode_forge`). For fixed `r`:
* **every forged index in `T`:** `a = 1` (`coef_eq_one`), and the AMD tag leaves at most `D + 2`
  keys `x` for each `G` (`amd_detect`, with the secret `s ‖ G`);
* **otherwise:** one token pins `G` at an index `w ∉ T` that depends only on `r` and `G(T)`: an
  honest token when `a ≠ 1` (`(a + 1)·G(h) = D(h)`), a forged one at an index outside `T` when
  `a = 1` (`G(z) + D(z) = τ_z`). Moving `G` by `c·bump` (zero on `T`, one at `w`) keeps
  everything the forgers see, so `(G, c) ↦ G + c·bump` maps the bad `G` times all `2¹²⁸` values
  of `c` injectively into the `G` of this case: for each `x`, at most a `2⁻¹²⁸` fraction.

Summing, at most `(D + 2)·#G` pairs `(x, G)` are bad for each `r`.

**Secrecy.** The tokens depend only on `G`, which the shift leaves alone, so `perfect_secrecy`
carries over to shares with tokens (`perfect_secrecy_tok`).
-/

namespace QedShare
namespace Token

open Shamir Poly

/-! ## Evaluating token polynomials -/

/-- `embed128` respects addition. -/
theorem embed128_add (a b : GF256) : embed128 (a + b) = embed128 a + embed128 b := by
  show _ = (⟨⟨⟨⟨a + b, 0 + 0⟩, 0 + 0⟩, 0 + 0⟩, 0 + 0⟩ : GF2_128)
  simp only [add_zero, embed128]

/-- Horner's rule on a cons. -/
theorem evalAt_cons (c : GF2_128) (G : List GF2_128) (z : GF2_128) :
    evalAt (c :: G) z = c + z * evalAt G z := rfl

/-- The empty polynomial is `0`. -/
theorem evalAt_nil (z : GF2_128) : evalAt [] z = 0 := rfl

/-- Evaluation is linear in the coefficients: `(e·G + e'·D)(z) = e·G(z) + e'·D(z)`. -/
theorem evalAt_lin (e e' : GF2_128) (G D : List GF2_128) (h : G.length = D.length)
    (z : GF2_128) :
    evalAt (List.zipWith (fun g d => e * g + e' * d) G D) z = e * evalAt G z + e' * evalAt D z := by
  induction G generalizing D with
  | nil =>
    cases D with
    | nil => simp [evalAt_nil]
    | cons _ _ => simp at h
  | cons g G ih =>
    cases D with
    | nil => simp at h
    | cons d D =>
      simp only [List.zipWith_cons_cons, evalAt_cons, ih D (by simpa using h)]
      ring

/-- Trailing zero coefficients do not change the value. -/
theorem evalAt_append_zeros (G : List GF2_128) (n : Nat) (z : GF2_128) :
    evalAt (G ++ List.replicate n 0) z = evalAt G z := by
  induction G with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.nil_append] at ih ⊢
      rw [List.replicate_succ, evalAt_cons, ih, evalAt_nil]
      simp
  | cons g G ih => rw [List.cons_append, evalAt_cons, evalAt_cons, ih]

/-- A GF(2⁸) polynomial at a GF(2⁸) point, computed in GF(2¹²⁸), is the embedded value. -/
theorem evalAt_map_embed (q : Poly) (u : GF256) :
    evalAt (q.map embed128) (embed128 u) = embed128 (Poly.eval q u) := by
  induction q with
  | nil => rfl
  | cons c q ih =>
    rw [List.map_cons, evalAt_cons, ih, Poly.eval, embed128_add, embed128_mul]

/-! ## The token check -/

/-- The token check passes exactly when every given token is the token of `G` at its index. -/
theorem tokensOk_iff (G : List GF2_128) (toks : List (GF256 × List GF256)) :
    tokensOk G toks = true ↔ ∀ q ∈ toks, ByteCoords.toBytes (tokenAt G q.1) = q.2 := by
  suffices h : ∀ b, toks.foldl
      (fun ok q => sameBytes (ByteCoords.toBytes (tokenAt G q.1)) q.2 && ok) b = true ↔
      b = true ∧ ∀ q ∈ toks, ByteCoords.toBytes (tokenAt G q.1) = q.2 by
    simpa [tokensOk] using h true
  induction toks with
  | nil => simp
  | cons q toks ih =>
    intro b
    rw [List.foldl_cons, ih, Bool.and_eq_true, sameBytes_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- If `decode` accepts, the AMD tag passed on `e`, and the tokens fit the `G` read from the
bytes before the key and tag. -/
theorem decode_isSome {k : Nat} {e : List GF256} {toks : List (GF256 × List GF256)}
    (h : (decode k e toks).isSome) :
    (Amd.decode e).isSome ∧ 16 * k ≤ e.length - 32 ∧
      tokensOk (coeffsOf k ((e.take (e.length - 32)).drop (e.length - 32 - 16 * k))) toks = true := by
  unfold decode at h
  split at h
  · simp at h
  · rename_i m hm
    have hm' : m = e.take (e.length - 32) := by
      unfold Amd.decode at hm
      split at hm
      · simp at hm
      · dsimp only at hm
        split at hm
        · exact (Option.some.inj hm).symm
        · simp at hm
    have hl : e.length ≥ 32 := by
      unfold Amd.decode at hm
      split at hm
      · simp at hm
      · omega
    subst hm'
    simp only [List.length_take, show min (e.length - 32) e.length = e.length - 32 by omega] at h
    by_cases h1 : e.length - 32 < 16 * k
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : tokensOk (coeffsOf k ((e.take (e.length - 32)).drop (e.length - 32 - 16 * k)))
          toks = true
      · exact ⟨by rw [hm]; rfl, by omega, h2⟩
      · simp [h2] at h

/-- Bytes `16j … 16j + 15` of `coeffBytes G` are the coefficient `G[j]`. -/
theorem coeffBytes_chunk (G : List GF2_128) (j : Nat) (hj : j < G.length) :
    ((coeffBytes G).drop (16 * j)).take 16 = ByteCoords.toBytes G[j] := by
  induction G generalizing j with
  | nil => simp at hj
  | cons g G ih =>
    have h16 : (ByteCoords.toBytes g).length = 16 :=
      (ByteCoords.length_toBytes g).trans GF2_128.width
    cases j with
    | zero => simp [coeffBytes, List.take_left' h16]
    | succ j =>
      simp only [coeffBytes, List.flatMap_cons, List.getElem_cons_succ] at ih ⊢
      rw [show 16 * (j + 1) = 16 + 16 * j by ring, ← List.drop_drop, List.drop_left' h16]
      exact ih j (by simpa using hj)

/-- `coeffsOf` has `k` entries. -/
theorem length_coeffsOf (k : Nat) (bs : List GF256) : (coeffsOf k bs).length = k := by
  simp [coeffsOf]

/-- **What forging does to the token polynomial.** Changing the bytes `E = s ‖ G ‖ x ‖ t` to
`a·E + Δ` changes the coefficients read back from them to `a·G + D`, where `D` is read from `Δ`
alone. -/
theorem coeffsOf_forge (a : GF256) (s : List GF256) (G : List GF2_128) (x : GF2_128)
    (Δ : List GF256) (hΔ : Δ.length = (encode s G x).length) :
    coeffsOf G.length (((Amd.forge a Δ (encode s G x)).take (s.length + 16 * G.length)).drop
        s.length)
      = List.zipWith (fun g d => embed128 a * g + 1 * d) G
          (coeffsOf G.length ((Δ.take (s.length + 16 * G.length)).drop s.length)) := by
  have hcb := length_coeffBytes G
  have hEl : (encode s G x).length = s.length + 16 * G.length + 32 := by
    simp [encode, Amd.length_encode, hcb]
  have hA : ((encode s G x).take (s.length + 16 * G.length)).drop s.length = coeffBytes G := by
    have hsplit : encode s G x = (s ++ coeffBytes G) ++
        (ByteCoords.toBytes x ++ ByteCoords.toBytes (Amd.tag (s ++ coeffBytes G) x)) := by
      simp [encode, Amd.encode]
    rw [hsplit, List.take_left' (by simp [hcb]), List.drop_left' rfl]
  apply List.ext_getElem
  · simp [length_coeffsOf]
  · intro j h1 h2
    have hj : j < G.length := by simpa [length_coeffsOf] using h1
    simp only [coeffsOf, List.getElem_map, List.getElem_range, List.getElem_zipWith, one_mul]
    rw [Amd.forge, List.take_zipWith, List.drop_zipWith, List.drop_zipWith, List.take_zipWith,
      hA, ofBytes_lin, coeffBytes_chunk G j hj, ByteCoords.ofBytes_toBytes]
    rw [coeffBytes_chunk G j hj, ByteCoords.length_toBytes, GF2_128.width]
    simp [hΔ, hEl]
    omega

/-- **The tokens that `decode` checks after a forgery.** If the changed bytes `a·E + Δ` decode,
every given token `(i, τ)` is `a·G(i) + D(i)`, with `D` read from `Δ` alone. -/
theorem tokens_of_decode_forge (a : GF256) (s : List GF256) (G : List GF2_128) (x : GF2_128)
    (Δ : List GF256) (hΔ : Δ.length = (encode s G x).length) (toks : List (GF256 × List GF256))
    (h : (decode G.length (Amd.forge a Δ (encode s G x)) toks).isSome) :
    (Amd.decode (Amd.forge a Δ (encode s G x))).isSome ∧
    ∀ q ∈ toks, ByteCoords.toBytes (embed128 a * tokenAt G q.1
      + tokenAt (coeffsOf G.length ((Δ.take (s.length + 16 * G.length)).drop s.length)) q.1)
        = q.2 := by
  obtain ⟨hA, -, hT⟩ := decode_isSome h
  refine ⟨hA, ?_⟩
  have hEl : (encode s G x).length = s.length + 16 * G.length + 32 := by
    simp [encode, Amd.length_encode, length_coeffBytes]
  have hFl : (Amd.forge a Δ (encode s G x)).length = s.length + 16 * G.length + 32 := by
    simp [Amd.forge, hΔ, hEl]
  rw [hFl, show s.length + 16 * G.length + 32 - 32 = s.length + 16 * G.length by omega,
    show s.length + 16 * G.length - 16 * G.length = s.length by omega,
    coeffsOf_forge a s G x Δ hΔ, tokensOk_iff] at hT
  intro q hq
  rw [← hT q hq, tokenAt, tokenAt, tokenAt, evalAt_lin _ _ _ _ (by rw [length_coeffsOf]), one_mul]

/-! ## Moving `G` at one index only -/

/-- A token polynomial (`k` coefficients) that is `0` at every index in `T` and `1` at `w`: the
vanishing polynomial of `T`, divided by its value at `w`, embedded in GF(2¹²⁸). -/
def bump (T : List GF256) (k : Nat) (w : GF256) : List GF2_128 :=
  (Poly.smul (Poly.eval (vanishing T) w)⁻¹ (vanishing T)).map embed128
    ++ List.replicate (k - (T.length + 1)) 0

/-- `bump` has `k` coefficients. -/
theorem length_bump (T : List GF256) (k : Nat) (w : GF256) (h : T.length + 1 ≤ k) :
    (bump T k w).length = k := by
  simp [bump, Poly.length_smul, length_vanishing]
  omega

/-- The token of `bump` at `u`. -/
theorem tokenAt_bump (T : List GF256) (k : Nat) (w u : GF256) :
    tokenAt (bump T k w) u
      = embed128 ((Poly.eval (vanishing T) w)⁻¹ * Poly.eval (vanishing T) u) := by
  rw [tokenAt, bump, evalAt_append_zeros, evalAt_map_embed, Poly.eval_smul]

/-- `bump` is `0` on `T`. -/
theorem tokenAt_bump_of_mem (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (k : Nat) (w t : GF256)
    (ht : t ∈ T) : tokenAt (bump T k w) t = 0 := by
  rw [tokenAt_bump, (eval_vanishing T hT).2 t ht, mul_zero]
  rfl

/-- `bump` is `1` at `w` (for `w ∉ T`). -/
theorem tokenAt_bump_self (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0) (k : Nat) (w : GF256)
    (hw : w ∉ T) : tokenAt (bump T k w) w = 1 := by
  rw [tokenAt_bump, inv_mul_cancel₀ (eval_vanishing_ne_zero T hT w hw)]
  rfl

/-- `G + c·bump`: the same tokens on `T`, the token at `w` moved by `c`. -/
def moveAt (T : List GF256) (k : Nat) (w : GF256) (c : GF2_128) (G : List GF2_128) :
    List GF2_128 :=
  List.zipWith (fun g l => 1 * g + c * l) G (bump T k w)

/-- `moveAt` keeps `k` coefficients. -/
theorem length_moveAt (T : List GF256) (k : Nat) (w : GF256) (c : GF2_128) (G : List GF2_128)
    (hG : G.length = k) (hk : T.length + 1 ≤ k) : (moveAt T k w c G).length = k := by
  simp [moveAt, hG, length_bump T k w hk]

/-- The tokens of `moveAt`. -/
theorem tokenAt_moveAt (T : List GF256) (k : Nat) (w : GF256) (c : GF2_128) (G : List GF2_128)
    (hG : G.length = k) (hk : T.length + 1 ≤ k) (u : GF256) :
    tokenAt (moveAt T k w c G) u = tokenAt G u + c * tokenAt (bump T k w) u := by
  rw [tokenAt, moveAt, evalAt_lin _ _ _ _ (by rw [hG, length_bump T k w hk]), one_mul]
  rfl

/-- `moveAt` with the same `c` is injective in `G`. -/
theorem moveAt_inj (T : List GF256) (k : Nat) (w : GF256) (c : GF2_128) (G G' : List GF2_128)
    (hG : G.length = k) (hG' : G'.length = k) (hk : T.length + 1 ≤ k)
    (h : moveAt T k w c G = moveAt T k w c G') : G = G' := by
  apply List.ext_getElem (by rw [hG, hG'])
  intro j h1 h2
  have hb : j < (bump T k w).length := by rw [length_bump T k w hk]; omega
  have := congrArg (fun l => l[j]?) h
  simp only [moveAt, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hb,
    Option.some.injEq, one_mul] at this
  exact add_right_cancel this

end Token

namespace Shamir

open Finset Poly

/-- The shares at the indices `xs`, each with its token. -/
def withTokens (E : List GF256) (G : List GF2_128) (r : List Poly) (xs : List GF256) :
    List (Share × List GF256) :=
  xs.map fun i => (shareAt E r i, ByteCoords.toBytes (Token.tokenAt G i))

/-- In characteristic 2, `u + v = w` gives `u = w + v`. -/
theorem eq_add_of_add_eq' {u v w : GF2_128} (h : u + v = w) : u = w + v := by
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `toBytes` is injective on GF(2¹²⁸). -/
theorem toBytes_inj {u v : GF2_128} (h : ByteCoords.toBytes u = ByteCoords.toBytes v) : u = v := by
  rw [← ByteCoords.ofBytes_toBytes u, h, ByteCoords.ofBytes_toBytes]

-- The linter walks the whole elaborated proof term and runs out of recursion depth on it.
set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- **End to end with share tokens (`qs3`): forgery detection with high probability, with no
case condition.** Take any secret `s`, forgers who hold the shares at the indices `T` (at most
`k − 1`, nonzero) with their tokens and turn them into any shares with tokens
`adv (shares at T)`, and honest shares at the indices `H` (at least one, none in `T`), all given
to `combine` together, the honest shares first. Count the random choices `(x, G, r)` (the AMD key, the token polynomial
with `k` coefficients, and valid split randomness for `E = encode s G x`) for which `combine`
accepts, the AMD tag and every token pass, but the rebuilt bytes differ from `E`. That count is
at most `D + 2` times the number of `(G, r)`. With `x` uniform over the `2¹²⁸` keys, the
probability is at most `(D + 2) / 2¹²⁸`, for every forging strategy, any number of honest shares
and any forged indices. -/
theorem combine_detects_forgery_tok (p : Params) (s : List GF256) (T H : List GF256)
    (hT : ∀ t ∈ T, t ≠ 0) (hTk : T.length ≤ p.k - 1) (hH : H ≠ []) (hHT : ∀ h ∈ H, h ∉ T)
    (adv : List (Share × List GF256) → List (Share × List GF256)) :
    {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = p.k ∧
        ValidRand p (s.length + 16 * p.k + 32) ω.2.2 ∧
        ∃ E', combine p.k ((withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 H
              ++ adv (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 T)).map (·.1)) = .ok E' ∧
          (Token.decode p.k E' ((withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 H
              ++ adv (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 T)).map
                fun q => (q.1.x, q.2))).isSome ∧
          E' ≠ Token.encode s ω.2.1 ω.1}.ncard
      ≤ (Amd.chooseD ((s.length + 16 * p.k + 15) / 16) + 2) *
          {G : List GF2_128 | G.length = p.k}.ncard *
          {r | ValidRand p (s.length + 16 * p.k + 32) r}.ncard := by
  classical
  set k := p.k with hkdef
  set N := s.length + 16 * k + 32 with hN
  set E0 : List GF256 := List.replicate N 0 with hE0def
  set D := Amd.chooseD ((s.length + 16 * k + 15) / 16) with hD
  have hk2 : T.length + 1 ≤ k := by have := p.hk; omega
  have hEl : ∀ x (G : List GF2_128), G.length = k → (Token.encode s G x).length = N := by
    intro x G hG
    simp [Token.encode, Amd.length_encode, Token.length_coeffBytes, hG, hN]
  have hE0 : E0.length = N := by simp [hE0def]
  have hs : ∀ x (G : List GF2_128), G.length = k → E0.length = (Token.encode s G x).length :=
    fun x G hG => by rw [hE0, hEl x G hG]
  -- Names for the pieces.
  let all : GF2_128 → List GF2_128 → List Poly → List (Share × List GF256) := fun x G r =>
    withTokens (Token.encode s G x) G r H ++ adv (withTokens (Token.encode s G x) G r T)
  let bad : GF2_128 → List GF2_128 → List Poly → Prop := fun x G r =>
    ∃ E', combine k ((all x G r).map (·.1)) = .ok E' ∧
      (Token.decode k E' ((all x G r).map fun q => (q.1.x, q.2))).isSome ∧
      E' ≠ Token.encode s G x
  let σ : GF2_128 → List GF2_128 → List Poly → List Poly := fun x G r =>
    shift T E0 (Token.encode s G x) r
  show {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = k ∧ ValidRand p N ω.2.2 ∧
      bad ω.1 ω.2.1 ω.2.2}.ncard ≤ _
  have hvalid : ∀ x G r, G.length = k → ValidRand p N r → ValidRand p N (σ x G r) := by
    intro x G r hG hr
    have := shift_valid p T hTk E0 (Token.encode s G x) (hs x G hG) r (hE0 ▸ hr)
    rwa [hE0] at this
  have hinv : ∀ x G r, G.length = k → ValidRand p N r → σ x G (σ x G r) = r :=
    fun x G r hG hr => shift_shift p T hTk E0 (Token.encode s G x) r (hE0 ▸ hr) (hs x G hG)
  -- Step 1: re-parametrize by `(x, G, r) ↦ (x, G, σ r)`.
  have hstep1 : {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = k ∧
        ValidRand p N ω.2.2 ∧ bad ω.1 ω.2.1 ω.2.2}.ncard
      = {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = k ∧ ValidRand p N ω.2.2 ∧
        bad ω.1 ω.2.1 (σ ω.1 ω.2.1 ω.2.2)}.ncard := by
    symm
    refine Set.ncard_congr (fun ω _ => (ω.1, ω.2.1, σ ω.1 ω.2.1 ω.2.2)) ?_ ?_ ?_
    · rintro ⟨x, G, r⟩ ⟨hG, hr, hb⟩
      exact ⟨hG, hvalid x G r hG hr, hb⟩
    · rintro ⟨x, G, r⟩ ⟨x', G', r'⟩ ⟨hG, hr, -⟩ ⟨hG', hr', -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      rw [← hinv x G r hG hr, he, hinv x G r' hG hr']
    · rintro ⟨x, G, r⟩ ⟨hG, hr, hb⟩
      refine ⟨(x, G, σ x G r), ⟨hG, hvalid x G r hG hr, ?_⟩, ?_⟩
      · show bad x G (σ x G (σ x G r))
        rw [hinv x G r hG hr]; exact hb
      · simp only [hinv x G r hG hr]
  -- Step 2: after the shift, the forgers see `V r G` (shares independent of `x` and `G`, tokens
  -- of `G` on `T`), and the change `(a, Δ)` depends only on `r` and their output.
  let V : List Poly → List GF2_128 → List (Share × List GF256) := fun r G => withTokens E0 G r T
  let Fv : List Poly → List GF2_128 → List (Share × List GF256) := fun r G => adv (V r G)
  let aF : List Poly → List (Share × List GF256) → GF256 := fun r Fl =>
    dot (lagrangeWeights (H ++ (Fl.map (·.1)).map (·.x)))
      (H.map (eval (vanishing T)) ++ (Fl.map (·.1)).map fun _ => 0)
  let ΔF : List Poly → List (Share × List GF256) → List GF256 := fun r Fl =>
    (List.range N).map fun b => dot (lagrangeWeights (H ++ (Fl.map (·.1)).map (·.x)))
      ((H.map (offsetAt T E0 r) ++ (Fl.map (·.1)).map (·.ys)).map (·.getD b 0))
  have hΔl : ∀ r Fl, (ΔF r Fl).length = N := by intro r Fl; simp [ΔF]
  have hview : ∀ x G r, G.length = k →
      withTokens (Token.encode s G x) G (σ x G r) T = V r G := by
    intro x G r hG
    have hv := view_shift T hT E0 (Token.encode s G x) (hs x G hG) r
    simp only [withTokens, V]
    apply List.map_congr_left
    intro t ht
    rw [List.map_inj_left.mp hv t ht]
  have hshares : ∀ x G r, G.length = k → (all x G (σ x G r)).map (·.1)
      = H.map (shareAt (Token.encode s G x) (σ x G r)) ++ (Fv r G).map (·.1) := by
    intro x G r hG
    simp only [all, List.map_append]
    rw [hview x G r hG]
    simp only [withTokens, List.map_map, Fv]
    rfl
  have htoks : ∀ x G r, G.length = k → (all x G (σ x G r)).map (fun q => (q.1.x, q.2))
      = H.map (fun h => (h, ByteCoords.toBytes (Token.tokenAt G h)))
        ++ (Fv r G).map (fun q => (q.1.x, q.2)) := by
    intro x G r hG
    simp only [all, List.map_append]
    rw [hview x G r hG]
    simp only [withTokens, List.map_map, Fv]
    congr 1
  have hrebuild : ∀ x G r, G.length = k → ValidRand p N r → ∀ E',
      combine k ((all x G (σ x G r)).map (·.1)) = .ok E' →
      E' = Amd.forge (aF r (Fv r G)) (ΔF r (Fv r G)) (Token.encode s G x) := by
    intro x G r hG hr E' hc
    rw [combine_ok_eq hc, hshares x G r hG, rebuild_eq T H hT hH E0 (Token.encode s G x)
      (hs x G hG) r (by rw [hr.1, hEl x G hG])]
    simp only [hEl x G hG, aF, ΔF, List.map_map]
  have hxs : ∀ x G r, G.length = k → ((all x G (σ x G r)).map (·.1)).map (·.x)
      = H ++ ((Fv r G).map (·.1)).map (·.x) := by
    intro x G r hG
    rw [hshares x G r hG]
    simp [List.map_append, List.map_map, Function.comp_def, shareAt]
  -- Step 3a: if every forged index is in `T`, then `a = 1`, and the AMD tag leaves at most
  -- `D + 2` keys for each `G`.
  let GA : List Poly → List GF2_128 → Prop := fun r G => ∀ q ∈ Fv r G, q.1.x ∈ T
  have hA : ∀ r, ValidRand p N r → ∀ G : List GF2_128, G.length = k → GA r G →
      (univ.filter fun x => bad x G (σ x G r)).card ≤ D + 2 := by
    intro r hr G hG hGA
    by_cases hex : ∃ x0, bad x0 G (σ x0 G r)
    swap
    · rw [Finset.card_eq_zero.mpr]
      · exact Nat.zero_le _
      · exact Finset.filter_eq_empty_iff.mpr fun x _ hx => hex ⟨x, hx⟩
    obtain ⟨x0, E', hc0, -, hne0⟩ := hex
    obtain ⟨hk0, hnd0, -, -⟩ := combine_ok_facts hc0
    rw [hxs x0 G r hG] at hnd0
    have hlen0 : k ≤ (H ++ ((Fv r G).map (·.1)).map (·.x)).length := by
      rw [← hxs x0 G r hG, List.length_map]; exact hk0
    have ha : aF r (Fv r G) = 1 := by
      have hcs : H.map (eval (vanishing T)) ++ ((Fv r G).map (·.1)).map (fun _ => (0 : GF256))
          = (H ++ ((Fv r G).map (·.1)).map (·.x)).map (eval (vanishing T)) := by
        rw [List.map_append]
        congr 1
        simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left fun q hq => ?_
        exact ((eval_vanishing T hT).2 _ (hGA q hq)).symm
      show dot _ _ = 1
      rw [hcs, coef_eq_one T _ hT hnd0 (by omega)]
    have hΔ : (ΔF r (Fv r G)).length = (s ++ Token.coeffBytes G).length + 32 := by
      rw [hΔl]; simp [Token.length_coeffBytes, hG, hN]
    have hid : ¬ (aF r (Fv r G) = 1 ∧ ∀ δ ∈ ΔF r (Fv r G), δ = 0) := by
      rintro ⟨h1, h0⟩
      apply hne0
      rw [hrebuild x0 G r hG hr E' hc0, h1]
      apply List.ext_getElem
      · simp [Amd.forge, hΔl, hEl x0 G hG]
      · intro i h1' h2'
        simp only [Amd.forge, List.getElem_zipWith, one_mul]
        rw [h0 _ (List.getElem_mem _), add_zero]
    have hDeq : Amd.chooseD (((s ++ Token.coeffBytes G).length + 15) / 16) = D := by
      simp [Token.length_coeffBytes, hG, hD]
    calc (univ.filter fun x => bad x G (σ x G r)).card
        ≤ (univ.filter fun x : GF2_128 => (Amd.decode (Amd.forge (aF r (Fv r G))
            (ΔF r (Fv r G)) (Amd.encode (s ++ Token.coeffBytes G) x))).isSome).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨E', hc, hd, -⟩ := hx
          rw [hrebuild x G r hG hr E' hc] at hd
          exact (Token.decode_isSome hd).1
      _ ≤ D + 2 := by
          rw [← hDeq]
          exact Amd.amd_detect _ _ (by rw [ha]; exact one_ne_zero) _ hΔ hid
  -- Step 3b: otherwise one token pins `G` at an index `w ∉ T` that depends only on what the
  -- forgers handed in.
  have hh : H.head hH ∈ H := List.head_mem hH
  let zq : List (Share × List GF256) → Option (Share × List GF256) := fun Fl =>
    Fl.find? fun q => decide (q.1.x ∉ T)
  let Dc : List Poly → List (Share × List GF256) → List GF2_128 := fun r Fl =>
    Token.coeffsOf k (((ΔF r Fl).take (s.length + 16 * k)).drop s.length)
  let w : List Poly → List (Share × List GF256) → GF256 := fun r Fl =>
    if aF r Fl = 1 then ((zq Fl).map (·.1.x)).getD 0 else H.head hH
  let v : List Poly → List (Share × List GF256) → GF2_128 := fun r Fl =>
    if aF r Fl = 1 then
      ((zq Fl).map fun q => ByteCoords.ofBytes q.2 + Token.tokenAt (Dc r Fl) q.1.x).getD 0
    else Token.tokenAt (Dc r Fl) (H.head hH) * (embed128 (aF r Fl) + 1)⁻¹
  have hpin : ∀ x G r, G.length = k → ValidRand p N r → ¬ GA r G → bad x G (σ x G r) →
      w r (Fv r G) ∉ T ∧ Token.tokenAt G (w r (Fv r G)) = v r (Fv r G) := by
    intro x G r hG hr hGA hb
    obtain ⟨E', hc, hd, -⟩ := hb
    rw [hrebuild x G r hG hr E' hc, htoks x G r hG] at hd
    have hall := (Token.tokens_of_decode_forge (aF r (Fv r G)) s G x (ΔF r (Fv r G))
      (by rw [hΔl, hEl x G hG]) _ (by rw [hG]; exact hd)).2
    rw [hG] at hall
    by_cases ha1 : aF r (Fv r G) = 1
    · have hex : ∃ q ∈ Fv r G, decide (q.1.x ∉ T) = true := by
        simp only [GA, not_forall] at hGA
        obtain ⟨q, hq, hn⟩ := hGA
        exact ⟨q, hq, by simpa using hn⟩
      obtain ⟨q, hzq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hqm : q ∈ Fv r G := List.mem_of_find?_eq_some hzq
      have hqT : q.1.x ∉ T := by simpa using List.find?_some hzq
      have hw : w r (Fv r G) = q.1.x := by
        dsimp only [w]
        simp only [ha1, ↓reduceIte]
        rw [show zq (Fv r G) = some q from hzq]
        rfl
      have hv : v r (Fv r G) = ByteCoords.ofBytes q.2 + Token.tokenAt (Dc r (Fv r G)) q.1.x := by
        dsimp only [v]
        simp only [ha1, ↓reduceIte]
        rw [show zq (Fv r G) = some q from hzq]
        rfl
      refine ⟨hw ▸ hqT, ?_⟩
      have hq := hall (q.1.x, q.2) (List.mem_append_right _ (List.mem_map.mpr ⟨q, hqm, rfl⟩))
      rw [ha1, embed128_one, one_mul] at hq
      rw [hw, hv]
      apply eq_add_of_add_eq'
      rw [← hq, ByteCoords.ofBytes_toBytes]
    · have hw : w r (Fv r G) = H.head hH := by simp [w, ha1]
      have hv : v r (Fv r G) = Token.tokenAt (Dc r (Fv r G)) (H.head hH)
          * (embed128 (aF r (Fv r G)) + 1)⁻¹ := by simp [v, ha1]
      refine ⟨hw ▸ hHT _ hh, ?_⟩
      have hq := toBytes_inj (hall (H.head hH, ByteCoords.toBytes (Token.tokenAt G (H.head hH)))
        (List.mem_append_left _ (List.mem_map.mpr ⟨_, hh, rfl⟩)))
      have hne : embed128 (aF r (Fv r G)) + 1 ≠ 0 := by
        rw [← embed128_one, ← Token.embed128_add]
        intro h0
        exact add_ne_zero_of_ne ha1 (embed128_injective (h0.trans Amd.embed128_zero.symm))
      dsimp only at hq
      rw [hw, hv, eq_mul_inv_iff_mul_eq₀ hne]
      calc Token.tokenAt G (H.head hH) * (embed128 (aF r (Fv r G)) + 1)
          = embed128 (aF r (Fv r G)) * Token.tokenAt G (H.head hH) + Token.tokenAt G (H.head hH) := by
            ring
        _ = embed128 (aF r (Fv r G)) * Token.tokenAt G (H.head hH)
            + (embed128 (aF r (Fv r G)) * Token.tokenAt G (H.head hH)
              + Token.tokenAt (Dc r (Fv r G)) (H.head hH)) := by rw [hq]
        _ = Token.tokenAt (Dc r (Fv r G)) (H.head hH) := by
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  -- Moving `G` at an index outside `T` changes nothing the forgers see.
  have hVmove : ∀ r G w c, G.length = k →
      V r (Token.moveAt T k w c G) = V r G := by
    intro r G w c hG
    simp only [V, withTokens]
    refine List.map_congr_left fun t ht => ?_
    rw [Token.tokenAt_moveAt T k w c G hG hk2, Token.tokenAt_bump_of_mem T hT k w t ht, mul_zero,
      add_zero]
  have hGs := List.finite_length_eq GF2_128 k
  set GsF := hGs.toFinset with hGsF
  have hmemG : ∀ G, G ∈ GsF ↔ G.length = k := fun G => by simp [GsF]
  -- Step 3b: for each `x`, at most a `2⁻¹²⁸` fraction of the `G` with a forged index outside `T`
  -- are bad: `(G, c) ↦ G + c·bump` is injective on the bad ones.
  have hB : ∀ r, ValidRand p N r → ∀ x,
      (GsF.filter fun G => ¬ GA r G ∧ bad x G (σ x G r)).card * 2 ^ 128
        ≤ (GsF.filter fun G => ¬ GA r G).card := by
    intro r hr x
    rw [← GF2_128.card, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun Gc => Token.moveAt T k (w r (Fv r Gc.1)) Gc.2 Gc.1) ?_ ?_
    · rintro ⟨G, c⟩ hGc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
        hmemG, Finset.coe_univ, Set.mem_univ, and_true] at hGc
      obtain ⟨hG, hGA, -⟩ := hGc
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hmemG]
      refine ⟨Token.length_moveAt T k _ c G hG hk2, ?_⟩
      show ¬ ∀ q ∈ adv (V r _), q.1.x ∈ T
      rw [hVmove r G _ c hG]
      exact hGA
    · rintro ⟨G, c⟩ hGc ⟨G', c'⟩ hGc' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
        hmemG, Finset.coe_univ, Set.mem_univ, and_true] at hGc hGc'
      obtain ⟨hG, hGA, hb⟩ := hGc
      obtain ⟨hG', hGA', hb'⟩ := hGc'
      simp only at he
      -- Same tokens on `T`, so the same forged shares, so the same `w` and pinned value.
      have hV : V r G = V r G' := by
        rw [← hVmove r G (w r (Fv r G)) c hG, he, hVmove r G' _ c' hG']
      have hF : Fv r G = Fv r G' := by simp only [Fv, hV]
      obtain ⟨hwT, hpinG⟩ := hpin x G r hG hr hGA hb
      obtain ⟨-, hpinG'⟩ := hpin x G' r hG' hr hGA' hb'
      rw [← hF] at he hpinG'
      have hc : c = c' := by
        have := congrArg (fun L => Token.tokenAt L (w r (Fv r G))) he
        rw [Token.tokenAt_moveAt T k _ c G hG hk2, Token.tokenAt_moveAt T k _ c' G' hG' hk2,
          Token.tokenAt_bump_self T hT k _ hwT, mul_one, mul_one, hpinG, hpinG'] at this
        exact add_left_cancel this
      subst hc
      rw [Token.moveAt_inj T k _ c G G' hG hG' hk2 he]
  -- Step 3: for each valid `r`, at most `(D + 2)·#G` pairs `(x, G)` are bad.
  have hper : ∀ r, ValidRand p N r →
      ((univ ×ˢ GsF).filter fun ω : GF2_128 × List GF2_128 => bad ω.1 ω.2 (σ ω.1 ω.2 r)).card
        ≤ (D + 2) * GsF.card := by
    intro r hr
    set GAF := GsF.filter fun G => GA r G
    set GBF := GsF.filter fun G => ¬ GA r G
    have hsub : ((univ ×ˢ GsF).filter fun ω : GF2_128 × List GF2_128 => bad ω.1 ω.2 (σ ω.1 ω.2 r))
        ⊆ (GAF.biUnion fun G => (univ.filter fun x => bad x G (σ x G r)).image fun x => (x, G))
          ∪ (univ.biUnion fun x =>
              (GsF.filter fun G => ¬ GA r G ∧ bad x G (σ x G r)).image fun G => (x, G)) := by
      rintro ⟨x, G⟩ hω
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hω
      obtain ⟨hG, hb⟩ := hω
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq, GAF]
      by_cases hGA : GA r G
      · exact Or.inl ⟨G, ⟨hG, hGA⟩, x, hb, rfl, rfl⟩
      · exact Or.inr ⟨x, G, ⟨hG, hGA, hb⟩, rfl, rfl⟩
    have hBsum : ∑ x : GF2_128, (GsF.filter fun G => ¬ GA r G ∧ bad x G (σ x G r)).card
        ≤ GBF.card := by
      have h1 : (∑ x : GF2_128, (GsF.filter fun G => ¬ GA r G ∧ bad x G (σ x G r)).card) * 2 ^ 128
          ≤ 2 ^ 128 * GBF.card := by
        rw [Finset.sum_mul]
        calc _ ≤ ∑ _x : GF2_128, GBF.card := Finset.sum_le_sum fun x _ => hB r hr x
          _ = 2 ^ 128 * GBF.card := by
            rw [Finset.sum_const, Finset.card_univ, GF2_128.card, smul_eq_mul]
      rw [mul_comm] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ ∑ G ∈ GAF, (D + 2) + GBF.card := by
          gcongr
          · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun G hG => ?_)
            simp only [GAF, Finset.mem_filter, hmemG] at hG
            exact Finset.card_image_le.trans (hA r hr G hG.1 hG.2)
          · exact Finset.card_biUnion_le.trans
              ((Finset.sum_le_sum fun x _ => Finset.card_image_le).trans hBsum)
      _ ≤ (D + 2) * GAF.card + (D + 2) * GBF.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
          gcongr
          exact Nat.le_mul_of_pos_left _ (by omega)
      _ = (D + 2) * GsF.card := by
          rw [← mul_add, Finset.card_filter_add_card_filter_not]
  -- Step 4: sum over the valid `r`.
  have hfin := validRand_finite p N
  set R := hfin.toFinset
  have hsub : {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = k ∧ ValidRand p N ω.2.2 ∧
        bad ω.1 ω.2.1 (σ ω.1 ω.2.1 ω.2.2)}
      ⊆ ↑(R.biUnion fun r => ((univ ×ˢ GsF).filter fun ω : GF2_128 × List GF2_128 =>
          bad ω.1 ω.2 (σ ω.1 ω.2 r)).image fun ω => (ω.1, ω.2, r)) := by
    rintro ⟨x, G, r⟩ ⟨hG, hr, hb⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, R, hmemG, Prod.exists, Prod.mk.injEq]
    exact ⟨r, hr, x, G, ⟨hG, hb⟩, rfl, rfl, rfl⟩
  calc _ = _ := hstep1
    _ ≤ (R.biUnion fun r => ((univ ×ˢ GsF).filter fun ω : GF2_128 × List GF2_128 =>
          bad ω.1 ω.2 (σ ω.1 ω.2 r)).image fun ω => (ω.1, ω.2, r)).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ ∑ r ∈ R, (((univ ×ˢ GsF).filter fun ω : GF2_128 × List GF2_128 =>
          bad ω.1 ω.2 (σ ω.1 ω.2 r)).image fun ω => (ω.1, ω.2, r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ R, (D + 2) * GsF.card := by
        refine Finset.sum_le_sum fun r hr => (Finset.card_image_le).trans (hper r ?_)
        simpa [R] using hr
    _ = (D + 2) * {G : List GF2_128 | G.length = k}.ncard * {r | ValidRand p N r}.ncard := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin,
          Set.ncard_eq_toFinset_card _ hGs, mul_comm]

/-- **Perfect secrecy with share tokens (`qs3`), counting form.** For any two secrets of the
same length and anything the holders of the shares at `T` (at most `k − 1`, nonzero) can see,
shares and tokens included, the number of random choices `(x, G, r)` that produce that view is
the same for both secrets. So `k − 1` shares with their tokens say nothing about the secret. The
bijection keeps `x` and `G` (hence every token) and shifts `r` as in `perfect_secrecy`. -/
theorem perfect_secrecy_tok (p : Params) (T : List GF256) (hT : ∀ t ∈ T, t ≠ 0)
    (hk : T.length ≤ p.k - 1) (s s' : List GF256) (hs : s.length = s'.length)
    (view : List (Share × List GF256)) :
    {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = p.k ∧
        ValidRand p (s.length + 16 * p.k + 32) ω.2.2 ∧
        withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 T = view}.ncard =
      {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = p.k ∧
        ValidRand p (s'.length + 16 * p.k + 32) ω.2.2 ∧
        withTokens (Token.encode s' ω.2.1 ω.1) ω.2.1 ω.2.2 T = view}.ncard := by
  have hEl : ∀ (u : List GF256) x (G : List GF2_128),
      (Token.encode u G x).length = u.length + 16 * G.length + 32 := by
    intro u x G
    simp [Token.encode, Amd.length_encode, Token.length_coeffBytes]
  have hlen : ∀ x (G : List GF2_128),
      (Token.encode s G x).length = (Token.encode s' G x).length := by
    intro x G; rw [hEl, hEl, hs]
  have hview : ∀ (u u' : List GF256) x (G : List GF2_128) r,
      (Token.encode u G x).length = (Token.encode u' G x).length →
      withTokens (Token.encode u' G x) G (shift T (Token.encode u G x) (Token.encode u' G x) r) T
        = withTokens (Token.encode u G x) G r T := by
    intro u u' x G r hl
    have hv := view_shift T hT _ _ hl r
    simp only [withTokens]
    refine List.map_congr_left fun t ht => ?_
    rw [← List.map_inj_left.mp hv t ht]
  rw [← hs]
  refine Set.ncard_congr
    (fun ω _ => (ω.1, ω.2.1, shift T (Token.encode s ω.2.1 ω.1) (Token.encode s' ω.2.1 ω.1) ω.2.2))
    ?_ ?_ ?_
  · rintro ⟨x, G, r⟩ ⟨hG, hr, hv⟩
    refine ⟨hG, ?_, by rw [hview s s' x G r (hlen x G)]; exact hv⟩
    have := shift_valid p T hk _ _ (hlen x G) r (by rw [hEl, hG]; exact hr)
    rwa [hEl, hG] at this
  · rintro ⟨x, G, r⟩ ⟨x', G', r'⟩ ⟨hG, hr, -⟩ ⟨hG', hr', -⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    rw [← shift_shift p T hk _ _ r (by rw [hEl, hG]; exact hr) (hlen x G), he,
      shift_shift p T hk _ _ r' (by rw [hEl, hG]; exact hr') (hlen x G)]
  · rintro ⟨x, G, r⟩ ⟨hG, hr, hv⟩
    have hr' : ValidRand p (Token.encode s G x).length r := by
      rw [hEl, hG]; exact hr
    have hss := shift_shift p T hk _ _ r hr' (hlen x G)
    refine ⟨(x, G, shift T (Token.encode s G x) (Token.encode s' G x) r), ⟨hG, ?_, ?_⟩, ?_⟩
    · have := shift_valid p T hk _ _ (hlen x G) r hr'
      rwa [hEl, hG] at this
    · show withTokens (Token.encode s G x) G _ T = view
      rw [← hview s s' x G _ (hlen x G), hss]; exact hv
    · simp only [Prod.mk.injEq, true_and]
      exact hss

end Shamir
end QedShare
