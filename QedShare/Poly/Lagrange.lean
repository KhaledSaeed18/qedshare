import QedShare.Poly.Vanishing

/-!
# Lagrange interpolation at zero

Given points `(x₀, y₀), …, (x_{m−1}, y_{m−1})` with distinct nonzero `xᵢ`, the value at `0` of the
unique polynomial of degree `< m` through them is

    f(0) = Σᵢ yᵢ · wᵢ,     wᵢ = Π_{j ≠ i} xⱼ / (xⱼ − xᵢ)

In GF(2⁸), `xⱼ − xᵢ = xⱼ + xᵢ`. The weights `wᵢ` depend only on the (public) `xᵢ`, so they are
computed once and reused for every byte of the secret.

Correctness of this formula is `interpolate_correct`, proved in the `proofs/` package with
Mathlib (ADR 0004).
-/

namespace QedShare
namespace Poly

open GF256

/-- The Lagrange weight of point `xi` at zero, given the *other* points:
`Π_{xⱼ ∈ others} xⱼ / (xⱼ + xi)`. -/
def weightAt (xi : GF256) (others : List GF256) : GF256 :=
  others.foldr (fun xj acc => xj * inv (xj + xi) * acc) 1

/-- The Lagrange weights at zero for the points `xs`: `wᵢ = weightAt xᵢ (xs without xᵢ)`. -/
def lagrangeWeights (xs : List GF256) : List GF256 :=
  xs.mapIdx (fun i xi => weightAt xi (xs.eraseIdx i))

/-- Dot product `Σᵢ wᵢ · yᵢ` (extra entries in the longer list are ignored). -/
def dot (ws ys : List GF256) : GF256 :=
  (List.zipWith (· * ·) ws ys).foldr (· + ·) 0

/-- The value at `0` of the polynomial through `(xᵢ, yᵢ)`, by Lagrange interpolation. -/
def interpolateAtZero (xs ys : List GF256) : GF256 :=
  dot (lagrangeWeights xs) ys

end Poly
end QedShare
