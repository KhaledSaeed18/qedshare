# Theorems

Single source of truth for what the project claims. Keep in sync with code and README.

Status: ⏳ planned · 🚧 in progress · ✅ proven (no `sorry`) · ❌ dropped

## Field — GF(2⁸)

| Name | Statement (plain English) | Strategy | Status |
|------|---------------------------|----------|--------|
| `add_comm`, `add_assoc`, `add_self` | Addition is XOR: commutative, associative, `a + a = 0` | `bv_decide` | ⏳ |
| `mul_eq_mulSpec` | Constant-time multiply equals textbook multiply for all inputs | `bv_decide` | ⏳ |
| `mul_comm`, `mul_assoc`, `mul_one` | Multiplication laws | `bv_decide` / via spec | ⏳ |
| `mul_add` | Distributivity | `bv_decide` | ⏳ |
| `mul_inv` | `a ≠ 0 → a * inv a = 1` | `decide` over 255 cases | ⏳ |

## Polynomials

| Name | Statement | Strategy | Status |
|------|-----------|----------|--------|
| `eval_zero` | A polynomial with constant term `s` evaluates to `s` at `x = 0` | induction | ⏳ |
| `horner_eq_sum` | Horner evaluation equals the sum-of-powers definition | induction | ⏳ |
| `interpolate_correct` | Given `k` points with distinct `x` on a degree `< k` poly, Lagrange at 0 returns `f(0)` | hardest proof; may need Mathlib | ⏳ |

## Shamir

| Name | Statement | Strategy | Status |
|------|-----------|----------|--------|
| `split_no_zero_index` | No share produced by `split` has `x = 0` | by construction | ⏳ |
| `split_distinct_indices` | All share indices from one split are distinct | by construction | ⏳ |
| `combine_split` | For any secret, any randomness, any `k` distinct shares of one split: `combine = secret` | from `interpolate_correct` | ⏳ |
| `perfect_secrecy` | For any `k − 1` shares and any two secrets, the number of random choices producing those shares is equal | counting argument | ⏳ |
| `combine_rejects_duplicates` | `combine` returns an error on duplicate `x` | by construction | ⏳ |

## Encoding

| Name | Statement | Strategy | Status |
|------|-----------|----------|--------|
| `decode_encode` | `decode (encode s) = some s` | induction / `simp` | ⏳ |

## Trusted base (not proven)

- Lean kernel and compiler, C toolchain.
- OS random number generator.
- `Lean.ofReduceBool` axiom (used by `bv_decide`).
- Timing behaviour of compiled code (we avoid branches/tables; we do not *prove* constant time).

Audit: `LeanShamir/Proofs/Axioms.lean` runs `#print axioms` on every headline theorem.
