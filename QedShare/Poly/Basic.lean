import QedShare.Field

/-!
# Polynomials over GF(2⁸)

A polynomial is a list of coefficients, **lowest degree first**: `[c₀, c₁, …, c_d]` stands for
`c₀ + c₁·x + … + c_d·x^d`. Trailing zeros are allowed (they don't change the value), so a list of
length `k` is a polynomial of degree `< k`.

Evaluation uses Horner's method: `c₀ + x·(c₁ + x·(c₂ + …))`.
-/

namespace QedShare

/-- A polynomial over GF(2⁸), as its coefficient list, lowest degree first. -/
abbrev Poly := List GF256

namespace Poly

open GF256

/-- Evaluate a polynomial at `x` with Horner's method. -/
def eval : Poly → GF256 → GF256
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

/-- `x ^ n` in GF(2⁸), by repeated multiplication. -/
def pow (x : GF256) : Nat → GF256
  | 0 => 1
  | n + 1 => x * pow x n

/-- The textbook "sum of powers" value of a polynomial whose first coefficient multiplies `xⁱ`:
`Σⱼ cⱼ · x^(i+j)`. With `i = 0` this is the usual `Σⱼ cⱼ · xʲ`. -/
def sumPowers : Poly → Nat → GF256 → GF256
  | [], _, _ => 0
  | c :: cs, i, x => c * pow x i + sumPowers cs (i + 1) x

/-- The empty (zero) polynomial is `0` everywhere. -/
@[simp] theorem eval_nil (x : GF256) : eval [] x = 0 := rfl
/-- Horner's rule: `(c + X·q)(x) = c + x·q(x)`. -/
@[simp] theorem eval_cons (c : GF256) (cs : Poly) (x : GF256) :
    eval (c :: cs) x = c + x * eval cs x := rfl

/-- A polynomial with constant term `s` evaluates to `s` at `x = 0`. -/
theorem eval_zero (s : GF256) (cs : Poly) : eval (s :: cs) 0 = s := by
  simp [zero_mul, add_zero]

/-- Shifting the starting power by one multiplies the sum by `x`. -/
theorem sumPowers_succ (cs : Poly) (i : Nat) (x : GF256) :
    sumPowers cs (i + 1) x = x * sumPowers cs i x := by
  induction cs generalizing i with
  | nil => simp [sumPowers, mul_zero]
  | cons c cs ih =>
    simp only [sumPowers, pow, ih, mul_add]
    rw [← mul_assoc, mul_comm c x, mul_assoc]

/-- Horner evaluation equals the sum-of-powers definition `Σⱼ cⱼ · xʲ`. -/
theorem horner_eq_sum (p : Poly) (x : GF256) : eval p x = sumPowers p 0 x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [eval_cons, sumPowers, pow, mul_one, sumPowers_succ, ih]

end Poly
end QedShare
