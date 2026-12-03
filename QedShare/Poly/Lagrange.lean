import QedShare.Poly.Vanishing

/-!
# Lagrange interpolation at zero

Given points `(x₀, y₀), …, (x_{m−1}, y_{m−1})` with distinct nonzero `xᵢ`, the value at `0` of the
unique polynomial of degree `< m` through them is

    f(0) = Σᵢ yᵢ · wᵢ,     wᵢ = Π_{j ≠ i} xⱼ / (xⱼ − xᵢ)

In GF(2⁸), `xⱼ − xᵢ = xⱼ + xᵢ`. The weights `wᵢ` depend only on the (public) `xᵢ`, so they are
computed once and reused for every byte of the secret.

Correctness of this formula is `interpolate_correct`, proved in the `proofs/` package with
Mathlib.

`interpolateAt z` is the same at any point `z`: `wᵢ(z) = Π_{j ≠ i} (z − xⱼ) / (xᵢ − xⱼ)`.
`combine` uses it to check that extra shares lie on the polynomial rebuilt from the first `k`
([README: Forged shares](https://github.com/KhaledSaeed18/qedshare#forged-shares)).
-/

namespace QedShare
namespace Poly

open GF256

/-- Product of a list of field elements. -/
def prodList (l : List GF256) : GF256 := l.foldr (· * ·) 1

/-- Sum of a list of field elements. -/
def sumList (l : List GF256) : GF256 := l.foldr (· + ·) 0

/-- The Lagrange weight at zero of point number `i` among the points `xs`:
`wᵢ = Π_{j ≠ i} xⱼ / (xⱼ + xᵢ)`. The test `j = i` is on public indices, not on secret data. -/
def weight (xs : List GF256) (i : Nat) : GF256 :=
  prodList ((List.range xs.length).map fun j =>
    if j = i then 1 else xs.getD j 0 * inv (xs.getD j 0 + xs.getD i 0))

/-- The Lagrange weights at zero for the points `xs`, one per point. -/
def lagrangeWeights (xs : List GF256) : List GF256 :=
  (List.range xs.length).map (weight xs)

/-- Dot product `Σᵢ wᵢ · yᵢ` (extra entries in the longer list are ignored). -/
def dot (ws ys : List GF256) : GF256 :=
  sumList (List.zipWith (· * ·) ws ys)

/-- The value at `0` of the polynomial through `(xᵢ, yᵢ)`, by Lagrange interpolation. -/
def interpolateAtZero (xs ys : List GF256) : GF256 :=
  dot (lagrangeWeights xs) ys

/-- The Lagrange weight at `z` of point number `i` among the points `xs`:
`wᵢ(z) = Π_{j ≠ i} (z + xⱼ) / (xᵢ + xⱼ)`. As in `weight`, the test `j = i` is on public
indices. -/
def weightAt (z : GF256) (xs : List GF256) (i : Nat) : GF256 :=
  prodList ((List.range xs.length).map fun j =>
    if j = i then 1 else (z + xs.getD j 0) * inv (xs.getD i 0 + xs.getD j 0))

/-- The Lagrange weights at `z` for the points `xs`, one per point. -/
def lagrangeWeightsAt (z : GF256) (xs : List GF256) : List GF256 :=
  (List.range xs.length).map (weightAt z xs)

/-- The value at `z` of the polynomial through `(xᵢ, yᵢ)`, by Lagrange interpolation. -/
def interpolateAt (z : GF256) (xs ys : List GF256) : GF256 :=
  dot (lagrangeWeightsAt z xs) ys

end Poly
end QedShare
