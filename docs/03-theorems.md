# Theorems

This is the single source of truth for what the project claims. Keep it in sync with the code and
the README.

Status: ⏳ planned · 🚧 in progress · ✅ proven (no `sorry`) · ❌ dropped

**Names:** each section gives a namespace. A theorem's full name in code is that namespace plus the
name in the table (e.g. `QedShare.GF256.mul_comm`). The namespace keeps our names apart from Lean's
own `mul_comm` and friends.

**Where:** `core` means the root package (no Mathlib). `proofs/` means the separate Mathlib package
(ADR 0004).

## Field: `QedShare.GF256`

| Name | Statement (plain English) | Strategy | Where | Status |
|------|---------------------------|----------|-------|--------|
| `add_comm`, `add_assoc`, `add_zero`, `add_self` | Addition is XOR: commutative, associative, `a + 0 = a`, `a + a = 0` | `bv_decide` | core | ✅ |
| `mul_eq_mulSpec` | Constant-time multiply equals textbook multiply for all inputs | `bv_decide` (16 input bits) | core | ✅ |
| `mul_comm`, `mul_one`, `mul_zero` | Basic multiplication laws | `bv_decide` on `mulSpec` | core | ✅ |
| `mul_add`, `add_mul` | Distributivity (both sides) | `bv_decide` (multiplication is linear over XOR) | core | ✅ |
| `mul_assoc` | Associativity | bit decomposition + `bv_decide` (fallback below; direct `bv_decide` timed out) | core | ✅ |
| `mul_inv` | `a ≠ 0 → a * inv a = 1` | `bv_decide` (8 input bits) | core | ✅ |

**`mul_assoc` fallback.** `bv_decide` hands the goal to a SAT solver, and SAT solvers are weak on
XOR-heavy circuits. With 24 input bits, associativity might be slow. If it is, prove that `mul` is
linear in each argument (`mul_add`, `add_mul`, by `bv_decide`). Then associativity only has to be
checked on basis bytes (`1, 2, 4, …, 128`): 8³ = 512 cases, done by `decide`. Measure this early
in Phase 1.

**Outcome (Phase 1):** direct `bv_decide` timed out at the default 10 s. The proof in
`QedShare/Field/Laws.lean` splits only `a` into its 8 bits (`decomp`), uses linearity in the left
argument (`mulByte_xor_left`), and proves associativity for a single-bit `a` with `bv_decide`
(`assoc_bit`, about 1 minute). No case split over `b` or `c` is needed.

## Polynomials: `QedShare.Poly`

| Name | Statement | Strategy | Where | Status |
|------|-----------|----------|-------|--------|
| `eval_zero` | A polynomial with constant term `s` evaluates to `s` at `x = 0` | induction | core | ✅ |
| `horner_eq_sum` | Horner evaluation equals the sum-of-powers definition | induction | core | ✅ |
| `eval_add`, `eval_mul`, `eval_smul` | Evaluation respects `+`, `*` and scaling | induction + field laws | core | ✅ |
| `eval_vanishing` | `g(x) = Πₜ (1 + x·t⁻¹)` has `g(0) = 1` and `g(t) = 0` for every `t ∈ T` (all `t ≠ 0`) | `eval_mul` + `mul_inv` | core | ✅ |
| `interpolate_correct` | Given `m ≥ k` points with distinct `x` on a polynomial of degree `< k`, Lagrange at 0 returns `f(0)` | `Field GF256` instance + Mathlib `Lagrange` | proofs/ | ✅ |

## Shamir: `QedShare.Shamir`

| Name | Statement | Strategy | Where | Status |
|------|-----------|----------|-------|--------|
| `Params.mk?_isSome_iff` | `Params.mk? k n` succeeds exactly when `2 ≤ k ≤ n ≤ 255` | `decide`/`omega` | core | ✅ |
| `split_length` | `split` returns exactly `n` shares, and each payload is as long as the secret | by construction | core | ✅ |
| `split_no_zero_index` | No share produced by `split` has `x = 0` | by construction | core | ✅ |
| `split_distinct_indices` | All share indices from one split are distinct | by construction | core | ✅ |
| `combine_split` | For any secret, any randomness, any `m ≥ k` distinct shares of one split: `combine k shares = .ok secret` | from `interpolate_correct` | proofs/ | ✅ |
| `perfect_secrecy` | For any set `T` of at most `k − 1` share indices and any two secrets `s`, `s'` of the same length, there is a **bijection** `σ` on the randomness with: shares on `T` of `split s r` = shares on `T` of `split s' (σ r)` | explicit shift, see below | core | ✅ |
| `perfect_secrecy_card` | Hence, for any observed values on `T`, exactly as many random choices produce them from `s` as from `s'`: the shares are equally likely for every secret | `Set.ncard_congr` with `σ` | proofs/ | ✅ |
| `validRand_finite` | For fixed `k` and secret length there are finitely many valid random choices, so the counts in `perfect_secrecy_card` are real (finite) numbers | image of `Fin len → Fin (k−1) → GF256` | proofs/ | ✅ |
| `combine_rejects_duplicates` | `combine` returns an error on duplicate `x` | by construction | core | ✅ |
| `combine_rejects_too_few` | `combine k shares` returns an error when there are fewer than `k` shares | by construction | core | ✅ |
| `combine_rejects_zero_index` | `combine` returns an error if any share has `x = 0` | by construction | core | ✅ |

**How `perfect_secrecy` is proved (no Mathlib needed).** Fix one secret byte, and let `f` be its
polynomial with `f(0) = s`. Take `g(x) = Πₜ∈T (1 + x·t⁻¹)` (in GF(2⁸), `−` is `+`). `g` has degree
`|T| ≤ k − 1`, `g(0) = 1` and `g(t) = 0` on `T` (`eval_vanishing`). Map the random coefficients of
`f` to those of `f + (s + s')·g`:

- The new constant term is `s + (s + s') = s'`.
- The values on `T` do not change, because `g` is 0 there.
- The map undoes itself (adding the same thing twice cancels in characteristic 2), so it is a
  bijection.

Doing this for every byte gives `σ`. Counting (`perfect_secrecy_card`) uses Mathlib's `Set.ncard`
and finiteness, so only that corollary lives in `proofs/`. `validRand_finite` shows the counted sets
are finite, so the equal counts are real numbers (an infinite set would have `ncard = 0`).

The theorem quantifies over **all** randomness, so it also rules out the classic bug of forcing a
nonzero leading coefficient. Such a `split` would not satisfy the theorem.

## Encoding: `QedShare.Encoding`

| Name | Statement | Strategy | Where | Status |
|------|-----------|----------|-------|--------|
| `decode_encode` | `decode (encode s) = .ok s` | induction / `simp` | core | ✅ |
| `stripTag_withTag` | Checking the CRC-32 tag of a tagged secret succeeds and returns the secret | `simp` | core | ✅ |

## Risk ranking

1. `interpolate_correct`: highest. It needs a `Field GF256` instance and a bridge between list
   polynomials and Mathlib's `Polynomial`. **Done:** `proofs/QedShareProofs/Field.lean`,
   `PolyBridge.lean`, `Interpolate.lean`; the executable weights were rewritten to be indexed
   (`weight xs i`) so they match `Lagrange.basis` term by term.
2. `mul_assoc` via `bv_decide`: medium. It might be slow; the fallback is above.
3. `perfect_secrecy`: medium-low. The construction is explicit, and the work is mostly in the
   bookkeeping across bytes.
4. Everything else: low (finite checks or proofs by construction).

## Trusted base (not proven)

- Lean kernel and compiler, C toolchain.
- OS random number generator (`/dev/urandom` via `IO.getRandomBytes`; see `04-threat-model.md`).
- One auxiliary axiom per `bv_decide` call, named `<theorem>._native.bv_decide.ax_…`. `bv_decide`
  gets an LRAT certificate from a SAT solver and checks it with compiled code; the axiom records
  that the compiled checker accepted it. So we trust the Lean compiler on that checker, not the
  SAT solver. (Older Lean versions used the single axiom `Lean.ofReduceBool` for this.)
- Standard axioms `propext`, `Classical.choice`, `Quot.sound` (used by Mathlib and most Lean proofs).
- Mathlib's definitions of `Polynomial` and `Lagrange` (we trust that they mean what they say).
- Timing behaviour of compiled code (we avoid branches/tables; we do not *prove* constant time).

Audit: `proofs/QedShareProofs/Axioms.lean` runs `#audit_axioms` (a checked `#print axioms`) on
every headline theorem. It prints each theorem's axioms and **fails the build** if any is outside
the list above: `sorryAx`, a `native_decide` axiom, or a user `axiom`. CI builds it in the
`proofs` job.
