import QedShareProofs.Forgery

/-!
# `combine` does not depend on the order of the shares

`combine_perm`: if `combine k shares` returns `v`, then so does `combine k shares'` for every
reordering `shares'` of `shares` (for `k ≥ 1`). `combine` treats the first `k` shares specially
(the rest are checked against them), so this is not obvious from its definition.

Proof. Suppose `combine` accepted `shares`. For each byte `b`, let `Q_b` be the polynomial
rebuilt from the first `k` shares: it has degree `< k`, and byte `b` of *every* given share is
`Q_b` at the share's index (`exists_polys_of_combine_ok`, from `fits_all`). That statement no
longer mentions the order. For any list of shares with distinct indices that all lie on such
polynomials:

* the consistency check passes (`consistent_of_polys`): the first `k` shares are `k` points of
  `Q_b`, so interpolating them gives `Q_b` back, at every other share's index too;
* the result is `Q_b(0)` for each byte (`interpolateShares_of_polys`).

The other checks of `combine` (count, no index `0`, distinct indices, equal lengths) do not
depend on the order either.
-/

namespace QedShare.Poly

open Finset

/-- Points on a polynomial with degree below their number: interpolating them at `z` gives the
polynomial's value at `z`. (`interpolateAt_correct` for a Mathlib polynomial.) -/
theorem interpolateAt_of_degree_lt (Q : Polynomial GF256) (xs : List GF256) (hnd : xs.Nodup)
    (hdeg : Q.degree < xs.length) (z : GF256) :
    interpolateAt z xs (xs.map fun x => Q.eval x) = Q.eval z := by
  have hdeg' : Q.degree < #(range xs.length) := by rw [card_range]; exact hdeg
  have key := congrArg (Polynomial.eval z)
    (Lagrange.eq_interpolate (s := range xs.length) (injOn_getD xs hnd) hdeg')
  rw [key, interpolateAt_eq_eval _ _ _ (by simp), Lagrange.interpolate_apply,
    Lagrange.interpolate_apply]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  have hj' := mem_range.mp hj
  rw [getD_of_lt _ _ (by simpa using hj'), List.getElem_map, getD_of_lt _ _ hj']

/-- Points on a polynomial with degree below their number: interpolating them at `0` gives the
polynomial's value at `0`. (`interpolate_correct` for a Mathlib polynomial.) -/
theorem interpolateAtZero_of_degree_lt (Q : Polynomial GF256) (xs : List GF256) (hnd : xs.Nodup)
    (hdeg : Q.degree < xs.length) :
    interpolateAtZero xs (xs.map fun x => Q.eval x) = Q.eval 0 := by
  have hdeg' : Q.degree < #(range xs.length) := by rw [card_range]; exact hdeg
  have key := congrArg (Polynomial.eval 0)
    (Lagrange.eq_interpolate (s := range xs.length) (injOn_getD xs hnd) hdeg')
  rw [key, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, interpolateAtZero,
    dot_eq_sum _ _ (by simp [lagrangeWeights])]
  simp only [lagrangeWeights, List.length_map, List.length_range]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Polynomial.eval_mul, Polynomial.eval_C, getD_of_lt _ _ (by simpa using hi'),
    getD_of_lt _ _ (by simpa using hi'), List.getElem_map, List.getElem_range,
    List.getElem_map, weight_eq_eval_basis xs i hi', getD_of_lt _ _ hi', _root_.mul_comm]

end QedShare.Poly

namespace QedShare.Shamir

open Poly Finset

/-- Exactly what `combine` checks before it returns a result. -/
theorem combine_eq_ok_iff {k : Nat} {shs : List Share} {v : List GF256} :
    combine k shs = .ok v ↔
      k ≤ shs.length ∧ (∀ sh ∈ shs, sh.x ≠ 0) ∧ (shs.map (·.x)).Nodup ∧
        (∀ sh ∈ shs, sh.ys.length = (shs.head?.map (·.ys.length)).getD 0) ∧
        consistent k shs = true ∧ interpolateShares shs = v := by
  unfold combine
  split_ifs with h1 h2 h3 h4 h5
  · simp; omega
  · simp only [List.any_eq_true, beq_iff_eq] at h2
    obtain ⟨sh, hsh, hx⟩ := h2
    simp only [false_iff, not_and]
    exact fun _ h0 => absurd hx (h0 sh hsh)
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h3
    simp [h3]
  · simp only [Bool.not_eq_true', List.all_eq_false, beq_iff_eq] at h4
    obtain ⟨sh, hsh, hl⟩ := h4
    simp only [false_iff, not_and]
    exact fun _ _ _ hlen => absurd (hlen sh hsh) hl
  · simp only [Bool.not_eq_true'] at h5
    simp [h5]
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, Bool.not_eq_false,
      List.all_eq_true, beq_iff_eq, List.any_eq_true, not_exists, not_and, not_lt] at h1 h2 h3 h4 h5
    simp only [Except.ok.injEq]
    exact ⟨fun h => ⟨h1, fun sh hsh hx => h2 sh hsh hx, h3, h4, h5, h⟩, fun h => h.2.2.2.2.2⟩

/-- Byte `b` of `interpolateShares shs` is the interpolation at `0` of the bytes `b`. -/
theorem getD_interpolateShares (shs : List Share) (b : Nat)
    (hb : b < (shs.head?.map (·.ys.length)).getD 0) :
    (interpolateShares shs).getD b 0
      = interpolateAtZero (shs.map (·.x)) (shs.map (·.ys.getD b 0)) := by
  simp [interpolateShares, interpolateAtZero, List.getD_eq_getElem?_getD, hb]

/-- The payload length of the first share of a non-empty list whose payloads all have length
`L`. -/
theorem headLen_eq {shs : List Share} {L : Nat} (hne : shs ≠ [])
    (hlen : ∀ sh ∈ shs, sh.ys.length = L) : (shs.head?.map (·.ys.length)).getD 0 = L := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simpa using hlen c (by simp)

/-- **What acceptance means, without the order.** If `combine` accepted (with `k ≥ 1`), there is
a polynomial of degree `< k` for each byte such that every given share, at every byte, is the
value of that polynomial at the share's index. -/
theorem exists_polys_of_combine_ok {k : Nat} (hk : 0 < k) {shs : List Share} {v : List GF256}
    (h : combine k shs = .ok v) :
    ∃ Q : Nat → Polynomial GF256, ∀ b < (shs.head?.map (·.ys.length)).getD 0,
      (Q b).degree < k ∧ ∀ s ∈ shs, s.ys.getD b 0 = (Q b).eval s.x := by
  obtain ⟨hkc, hnd, hlen, hcons⟩ := combine_ok_facts h
  have hne : shs ≠ [] := by rintro rfl; simp at hkc; omega
  have hbase_len : (shs.take k).length = k := by simp; omega
  have hbase_ne : shs.take k ≠ [] := by
    intro h0
    rw [h0] at hbase_len
    simp at hbase_len; omega
  have hLb : ((shs.take k).head?.map (·.ys.length)).getD 0
      = (shs.head?.map (·.ys.length)).getD 0 :=
    headLen_eq hbase_ne fun sh hsh => hlen sh (List.mem_of_mem_take hsh)
  have hndB : ((shs.take k).map (·.x)).Nodup := hnd.sublist ((List.take_sublist _ _).map _)
  refine ⟨fun b => Lagrange.interpolate (range ((shs.take k).map (·.x)).length)
    (fun j => ((shs.take k).map (·.x)).getD j 0)
    (fun j => ((shs.take k).map (·.ys.getD b 0)).getD j 0), fun b hb => ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ (injOn_getD _ hndB)) ?_
    rw [card_range]
    simp only [List.length_map, List.length_take]
    exact_mod_cast Nat.min_le_left _ _
  · intro s hs
    rw [fits_all hnd hcons b (hLb ▸ hb) s hs, interpolateAt_eq_eval _ _ _ (by simp)]

/-- Shares with distinct indices that all lie on polynomials of degree `< k` (one per byte) pass
the consistency check, whatever their order. -/
theorem consistent_of_polys {k : Nat} (hk : 0 < k) {shs : List Share} {L : Nat}
    (hkc : k ≤ shs.length) (hnd : (shs.map (·.x)).Nodup)
    (hlen : ∀ sh ∈ shs, sh.ys.length = L) (Q : Nat → Polynomial GF256)
    (hQ : ∀ b < L, (Q b).degree < k ∧ ∀ s ∈ shs, s.ys.getD b 0 = (Q b).eval s.x) :
    consistent k shs = true := by
  rw [consistent, List.all_eq_true]
  intro sh hsh
  have hshm : sh ∈ shs := List.mem_of_mem_drop hsh
  have hbase_len : (shs.take k).length = k := by simp; omega
  have hbase_ne : shs.take k ≠ [] := by
    intro h0
    rw [h0] at hbase_len
    simp at hbase_len; omega
  have hLb : ((shs.take k).head?.map (·.ys.length)).getD 0 = L :=
    headLen_eq hbase_ne fun s hs => hlen s (List.mem_of_mem_take hs)
  have hndB : ((shs.take k).map (·.x)).Nodup := hnd.sublist ((List.take_sublist _ _).map _)
  rw [fits, sameBytes_iff]
  apply List.ext_getElem
  · rw [hlen sh hshm]
    simp [interpolateSharesAt, hLb]
  · intro b h1 h2
    have hb : b < L := hlen sh hshm ▸ h2
    obtain ⟨hdeg, hon⟩ := hQ b hb
    have hys : (shs.take k).map (·.ys.getD b 0)
        = ((shs.take k).map (·.x)).map fun x => (Q b).eval x := by
      rw [List.map_map]
      exact List.map_congr_left fun s hs => hon s (List.mem_of_mem_take hs)
    have h := getD_interpolateSharesAt sh.x (shs.take k) b (hLb ▸ hb)
    rw [hys, interpolateAt_of_degree_lt (Q b) _ hndB (by rw [List.length_map, hbase_len]; exact hdeg),
      ← hon sh hshm] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Shares with distinct indices that all lie on polynomials of degree below their number (one
per byte) rebuild, at each byte, the value of that byte's polynomial at `0`. -/
theorem interpolateShares_of_polys {shs : List Share} {L : Nat}
    (hhead : (shs.head?.map (·.ys.length)).getD 0 = L) (hnd : (shs.map (·.x)).Nodup)
    (Q : Nat → Polynomial GF256)
    (hQ : ∀ b < L, (Q b).degree < shs.length ∧ ∀ s ∈ shs, s.ys.getD b 0 = (Q b).eval s.x) :
    interpolateShares shs = (List.range L).map fun b => (Q b).eval 0 := by
  apply List.ext_getElem
  · simp [interpolateShares, hhead]
  · intro b h1 h2
    have hb : b < L := by simpa using h2
    obtain ⟨hdeg, hon⟩ := hQ b hb
    have hys : shs.map (·.ys.getD b 0) = (shs.map (·.x)).map fun x => (Q b).eval x := by
      rw [List.map_map]
      exact List.map_congr_left fun s hs => hon s hs
    have h := getD_interpolateShares shs b (hhead ▸ hb)
    rw [hys, interpolateAtZero_of_degree_lt (Q b) _ hnd (by simpa using hdeg)] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h
    simp [h]

/-- **`combine` does not depend on the order of the shares.** If `combine k` returns `v` for a
list of shares, it returns the same `v` for every reordering of that list (`k ≥ 1`). -/
theorem combine_perm {k : Nat} (hk : 0 < k) {shs shs' : List Share} (hperm : shs.Perm shs')
    {v : List GF256} (h : combine k shs = .ok v) : combine k shs' = .ok v := by
  obtain ⟨Q, hQ⟩ := exists_polys_of_combine_ok hk h
  obtain ⟨hkc, h0, hnd, hlen, -, hv⟩ := combine_eq_ok_iff.mp h
  set L := (shs.head?.map (·.ys.length)).getD 0 with hL
  have hkc' : k ≤ shs'.length := hperm.length_eq ▸ hkc
  have hne : shs ≠ [] := by rintro rfl; simp at hkc; omega
  have hne' : shs' ≠ [] := by rintro rfl; simp at hkc'; omega
  have hnd' : (shs'.map (·.x)).Nodup := (hperm.map _).nodup_iff.mp hnd
  have hlen' : ∀ sh ∈ shs', sh.ys.length = L := fun sh hsh => hlen sh (hperm.mem_iff.mpr hsh)
  have hhead' : (shs'.head?.map (·.ys.length)).getD 0 = L := headLen_eq hne' hlen'
  have hQ' : ∀ b < L, (Q b).degree < k ∧ ∀ s ∈ shs', s.ys.getD b 0 = (Q b).eval s.x :=
    fun b hb => ⟨(hQ b hb).1, fun s hs => (hQ b hb).2 s (hperm.mem_iff.mpr hs)⟩
  have hres : ∀ {l : List Share}, k ≤ l.length → (l.map (·.x)).Nodup →
      (l.head?.map (·.ys.length)).getD 0 = L →
      (∀ b < L, (Q b).degree < k ∧ ∀ s ∈ l, s.ys.getD b 0 = (Q b).eval s.x) →
      interpolateShares l = (List.range L).map fun b => (Q b).eval 0 := by
    intro l hkl hndl hheadl hQl
    refine interpolateShares_of_polys hheadl hndl Q fun b hb => ⟨?_, (hQl b hb).2⟩
    exact lt_of_lt_of_le (hQl b hb).1 (by exact_mod_cast hkl)
  refine combine_eq_ok_iff.mpr ⟨hkc', fun sh hsh => h0 sh (hperm.mem_iff.mpr hsh), hnd',
    fun sh hsh => (hlen' sh hsh).trans hhead'.symm,
    consistent_of_polys hk hkc' hnd' hlen' Q hQ', ?_⟩
  rw [hres hkc' hnd' hhead' hQ', ← hv, hres hkc hnd rfl hQ]

/-- `combine` accepts a list of shares with result `v` exactly when it accepts any reordering of
it with result `v`. -/
theorem combine_perm_iff {k : Nat} (hk : 0 < k) {shs shs' : List Share} (hperm : shs.Perm shs')
    (v : List GF256) : combine k shs = .ok v ↔ combine k shs' = .ok v :=
  ⟨combine_perm hk hperm, combine_perm hk hperm.symm⟩

end QedShare.Shamir
