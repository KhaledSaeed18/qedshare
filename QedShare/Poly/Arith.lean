import QedShare.Poly.Basic

/-!
# Polynomial arithmetic

Addition, scaling and multiplication of coefficient lists, each with a theorem that evaluation
respects it (`eval_add`, `eval_smul`, `eval_mul`). These are the building blocks for the
vanishing polynomial used in the proof of `perfect_secrecy`.
-/

namespace QedShare
namespace Poly

open GF256

/-- Coefficient-wise sum of two polynomials (the shorter one is padded with zeros). -/
def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- Multiply every coefficient by the scalar `c`. -/
def smul (c : GF256) (p : Poly) : Poly := p.map (c * ·)

/-- Product of two polynomials (schoolbook): `(a + x·p)·q = a·q + x·(p·q)`. -/
def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- Adding the empty (zero) polynomial on the left changes nothing. -/
@[simp] theorem add_nil_left (q : Poly) : add [] q = q := by cases q <;> rfl
/-- Adding the empty (zero) polynomial on the right changes nothing. -/
@[simp] theorem add_nil_right (p : Poly) : add p [] = p := by cases p <;> rfl
/-- Polynomials are added coefficient by coefficient, lowest degree first. -/
@[simp] theorem add_cons_cons (a b : GF256) (p q : Poly) :
    add (a :: p) (b :: q) = (a + b) :: add p q := rfl

/-- Evaluation respects polynomial addition. -/
theorem eval_add (p q : Poly) (x : GF256) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add_zero]
    | cons b q =>
      simp only [add_cons_cons, eval_cons, ih, mul_add]
      -- (a + b) + (x·P + x·Q) = (a + x·P) + (b + x·Q)
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc, add_comm b, add_assoc]

/-- Evaluation respects scaling. -/
theorem eval_smul (c : GF256) (p : Poly) (x : GF256) : eval (smul c p) x = c * eval p x := by
  induction p with
  | nil => simp [smul, mul_zero]
  | cons a p ih =>
    simp only [smul, List.map_cons] at ih ⊢
    simp only [eval_cons, ih, mul_add]
    rw [← mul_assoc, mul_comm x c, mul_assoc]

/-- Evaluation respects polynomial multiplication. -/
theorem eval_mul (p q : Poly) (x : GF256) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, zero_mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_smul, eval_cons, ih, zero_add, add_mul]
    rw [mul_assoc]

end Poly
end QedShare
