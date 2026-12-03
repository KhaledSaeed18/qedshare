import QedShare.Shamir.Params
import QedShare.Shamir.Share

/-!
# Splitting a secret

Each secret byte `s` gets its own polynomial `f(x) = s + r₁·x + … + r_{k−1}·x^{k−1}`, where
`r₁ … r_{k−1}` are random. Share `i` (for `i = 1 … n`) is the point `x = i` together with the
values of all those polynomials at `x`.

`split` is pure: the random coefficients are an **argument**. Only the CLI reads the OS
random number generator. Theorems can therefore talk about *every* possible choice of randomness.
-/

namespace QedShare
namespace Shamir

open Poly

/-- The share indices `1, 2, …, n` as field elements. -/
def indices (n : Nat) : List GF256 := (List.range n).map fun i => ⟨(i + 1).toUInt8⟩

/-- Randomness of the right shape for `p` and a secret of length `len`: one list of `k − 1`
coefficients per secret byte. -/
def ValidRand (p : Params) (len : Nat) (rand : List Poly) : Prop :=
  rand.length = len ∧ ∀ r ∈ rand, r.length = p.k - 1

/-- Deciding `ValidRand` with `List.all`, which runs as a loop. (The generic instance for
`∀ r ∈ rand, …` recurses once per secret byte and can overflow the stack on large secrets.) -/
instance (p : Params) (len : Nat) (rand : List Poly) : Decidable (ValidRand p len rand) :=
  decidable_of_iff (rand.length = len ∧ rand.all (·.length == p.k - 1) = true)
    (by simp [ValidRand])

/-- The share at index `x`: the value at `x` of every byte's polynomial `s :: r`. -/
def shareAt (secret : List GF256) (rand : List Poly) (x : GF256) : Share :=
  ⟨x, List.zipWith (fun s r => eval (s :: r) x) secret rand⟩

/-- Why `split` refused to run. -/
inductive SplitError where
  /-- The randomness does not have one list of `k − 1` coefficients per secret byte. -/
  | badRandomness
  deriving DecidableEq, Repr

/-- Split `secret` into `p.n` shares with threshold `p.k`, using the random coefficients `rand`
(one list of `k − 1` coefficients per secret byte). -/
def split (p : Params) (secret : List GF256) (rand : List Poly) :
    Except SplitError (List Share) :=
  if ValidRand p secret.length rand then
    .ok ((indices p.n).map (shareAt secret rand))
  else
    .error .badRandomness

/-! ## Facts about indices -/

/-- The share indices of a split are `1, 2, …, n`. -/
theorem mem_indices {n : Nat} {x : GF256} :
    x ∈ indices n ↔ ∃ i, i < n ∧ x = ⟨(i + 1).toUInt8⟩ := by
  simp [indices, eq_comm]

/-- There are exactly `n` share indices. -/
theorem length_indices (n : Nat) : (indices n).length = n := by simp [indices]

/-- No share index is `0` (as long as `n ≤ 255`). -/
theorem indices_ne_zero {n : Nat} (hn : n ≤ 255) {x : GF256} (hx : x ∈ indices n) : x ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_indices.mp hx
  intro h
  have h' := congrArg (fun g : GF256 => g.val.toNat) h
  simp [Nat.toUInt8, UInt8.toNat_ofNat] at h'
  omega

/-- The share indices are distinct (as long as `n ≤ 255`). -/
theorem indices_nodup {n : Nat} (hn : n ≤ 255) : (indices n).Nodup := by
  unfold indices
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj hne h
  have h' := congrArg (fun g : GF256 => g.val.toNat) h
  simp [Nat.toUInt8, UInt8.toNat_ofNat] at h' hi hj
  omega

/-! ## Facts about `split` -/

/-- If `split` succeeds, it returns exactly the shares at indices `1 … n`. -/
theorem split_eq {p : Params} {secret : List GF256} {rand : List Poly} {shares : List Share}
    (h : split p secret rand = .ok shares) :
    ValidRand p secret.length rand ∧ shares = (indices p.n).map (shareAt secret rand) := by
  unfold split at h
  split at h
  · exact ⟨by assumption, (Except.ok.inj h).symm⟩
  · cases h

/-- `split` returns exactly `n` shares, each with one payload value per secret byte. -/
theorem split_length {p : Params} {secret : List GF256} {rand : List Poly} {shares : List Share}
    (h : split p secret rand = .ok shares) :
    shares.length = p.n ∧ ∀ sh ∈ shares, sh.ys.length = secret.length := by
  obtain ⟨⟨hlen, _⟩, rfl⟩ := split_eq h
  refine ⟨by simp [length_indices], ?_⟩
  intro sh hsh
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hsh
  simp [shareAt, hlen]

/-- No share produced by `split` has index `x = 0` (the share at `0` would be the secret). -/
theorem split_no_zero_index {p : Params} {secret : List GF256} {rand : List Poly}
    {shares : List Share} (h : split p secret rand = .ok shares) :
    ∀ sh ∈ shares, sh.x ≠ 0 := by
  obtain ⟨_, rfl⟩ := split_eq h
  intro sh hsh
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsh
  exact indices_ne_zero p.hn hx

/-- All share indices produced by one `split` are distinct. -/
theorem split_distinct_indices {p : Params} {secret : List GF256} {rand : List Poly}
    {shares : List Share} (h : split p secret rand = .ok shares) :
    (shares.map (·.x)).Nodup := by
  obtain ⟨_, rfl⟩ := split_eq h
  simpa [List.map_map, shareAt, Function.comp_def] using indices_nodup p.hn

end Shamir
end QedShare
