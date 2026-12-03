import QedShareProofs.CombinePerm
import QedShareProofs.TokenEndToEnd

/-!
# The forgery bounds hold for every order of the shares

`combine_detects_forgery_whp` (`qs2`) and `combine_detects_forgery_tok` (`qs3`) are stated with
the honest shares first and the forgers' shares after them. `combine` checks the shares after the
first `k` against the first `k`, so its definition does depend on the order.

Here the same bounds are proved for **any** order: the shares are passed through an arbitrary
function `arrange` that may reorder them (it returns a permutation of its input; which one may
depend on the shares themselves, so the forgers may choose the order after seeing everything).
`combine` gives the same result for every order (`combine_perm`), and the token check looks at
every share (`Token.decode_perm`), so the set of bad random choices is the same set as before.
-/

namespace QedShare
namespace Token

open Shamir

/-- The token check does not depend on the order of the `(index, token)` pairs. -/
theorem tokensOk_perm (G : List GF2_128) {toks toks' : List (GF256 × List GF256)}
    (h : toks.Perm toks') : tokensOk G toks = tokensOk G toks' := by
  rw [Bool.eq_iff_iff, tokensOk_iff, tokensOk_iff]
  exact ⟨fun H q hq => H q (h.mem_iff.mpr hq), fun H q hq => H q (h.mem_iff.mp hq)⟩

/-- `Token.decode` does not depend on the order of the `(index, token)` pairs. -/
theorem decode_perm (k : Nat) (e : List GF256) {toks toks' : List (GF256 × List GF256)}
    (h : toks.Perm toks') : decode k e toks = decode k e toks' := by
  simp only [decode, tokensOk_perm _ h]

end Token

namespace Shamir

open Finset Poly Amd

/-- **`qs2` end to end, in any order.** `combine_detects_forgery_whp` with the given shares
passed through any reordering `arrange`: the same bound holds. -/
theorem combine_detects_forgery_whp_any_order (p : Params) (s : List GF256) (T H : List GF256)
    (hT : ∀ t ∈ T, t ≠ 0) (hTk : T.length ≤ p.k - 1) (hH : H ≠ []) (hHT : ∀ h ∈ H, h ∉ T)
    (adv : List Share → List Share)
    (hcase : H.length = 1 ∨ ∀ v, ∀ sh ∈ adv v, sh.x ∈ T)
    (arrange : List Share → List Share) (harr : ∀ l, (arrange l).Perm l) :
    {ω : GF2_128 × List Poly | ValidRand p (s.length + 32) ω.2 ∧
        ∃ E', combine p.k (arrange (H.map (shareAt (encode s ω.1) ω.2)
            ++ adv (T.map (shareAt (encode s ω.1) ω.2)))) = .ok E' ∧
          (decode E').isSome ∧ E' ≠ encode s ω.1}.ncard
      ≤ (chooseD ((s.length + 15) / 16) + 2) * {r | ValidRand p (s.length + 32) r}.ncard := by
  have hk : 0 < p.k := by have := p.hk; omega
  refine le_of_eq_of_le (congrArg Set.ncard ?_)
    (combine_detects_forgery_whp p s T H hT hTk hH hHT adv hcase)
  ext ω
  constructor
  · rintro ⟨hv, E', hc, hd, hne⟩
    exact ⟨hv, E', (combine_perm_iff hk (harr _) E').mp hc, hd, hne⟩
  · rintro ⟨hv, E', hc, hd, hne⟩
    exact ⟨hv, E', (combine_perm_iff hk (harr _) E').mpr hc, hd, hne⟩

/-- **`qs3` end to end, in any order, with no case condition.** `combine_detects_forgery_tok`
with the given shares (and their tokens) passed through any reordering `arrange`: the same bound
holds. So the bound does not depend on where the forged shares stand among the honest ones. -/
theorem combine_detects_forgery_tok_any_order (p : Params) (s : List GF256) (T H : List GF256)
    (hT : ∀ t ∈ T, t ≠ 0) (hTk : T.length ≤ p.k - 1) (hH : H ≠ []) (hHT : ∀ h ∈ H, h ∉ T)
    (adv : List (Share × List GF256) → List (Share × List GF256))
    (arrange : List (Share × List GF256) → List (Share × List GF256))
    (harr : ∀ l, (arrange l).Perm l) :
    {ω : GF2_128 × List GF2_128 × List Poly | ω.2.1.length = p.k ∧
        ValidRand p (s.length + 16 * p.k + 32) ω.2.2 ∧
        ∃ E', combine p.k ((arrange (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 H
              ++ adv (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 T))).map (·.1)) = .ok E' ∧
          (Token.decode p.k E' ((arrange (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 H
              ++ adv (withTokens (Token.encode s ω.2.1 ω.1) ω.2.1 ω.2.2 T))).map
                fun q => (q.1.x, q.2))).isSome ∧
          E' ≠ Token.encode s ω.2.1 ω.1}.ncard
      ≤ (Amd.chooseD ((s.length + 16 * p.k + 15) / 16) + 2) *
          {G : List GF2_128 | G.length = p.k}.ncard *
          {r | ValidRand p (s.length + 16 * p.k + 32) r}.ncard := by
  have hk : 0 < p.k := by have := p.hk; omega
  refine le_of_eq_of_le (congrArg Set.ncard ?_)
    (combine_detects_forgery_tok p s T H hT hTk hH hHT adv)
  ext ω
  constructor
  · rintro ⟨hG, hv, E', hc, hd, hne⟩
    refine ⟨hG, hv, E', (combine_perm_iff hk ((harr _).map _) E').mp hc, ?_, hne⟩
    rwa [← Token.decode_perm p.k E' ((harr _).map _)]
  · rintro ⟨hG, hv, E', hc, hd, hne⟩
    refine ⟨hG, hv, E', (combine_perm_iff hk ((harr _).map _) E').mpr hc, ?_, hne⟩
    rwa [Token.decode_perm p.k E' ((harr _).map _)]

end Shamir
end QedShare
