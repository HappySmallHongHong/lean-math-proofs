import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1299
-- Chan, Integers 25 (2025), A7, Lemma 4, p.2.
theorem solution (a c e x y : ℤ) (ha : a ≠ 0) (hx : x ≠ 0)
    (h : y^2 = a*x^4+c*x^2+e) :
    ∃ X Y : ℤ, X ≠ 0 ∧ Y^2 = X^3+c*X^2+a*e*X := by
  refine ⟨a*x^2, a*x*y, mul_ne_zero ha (pow_ne_zero _ hx), ?_⟩
  calc
    (a*x*y)^2 = a^2*x^2*y^2 := by ring
    _ = a^2*x^2*(a*x^4+c*x^2+e) := by rw [h]
    _ = _ := by ring
#print axioms solution
end LeanMathProofs.Range1251_1300.N1299
