import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1382
/-! UKMT Maclaurin2025 Q1. Cuboid height10, square base x², cylindrical tank area360. Water initially depth10, on side depth9.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Paper.pdf#page=3 -/
theorem classify (x v : ℝ) (hx : 0<x)
    (h1 : v=10*(360-x^2)) (h2 : v=9*(360-10*x)) :
    x=12 ∧ v=2160 ∧ 9-v/360=3 := by
  have hf : (x-12)*(x+3)=0 := by nlinarith only [h1,h2]
  have hx' : x=12 := by rcases mul_eq_zero.mp hf with h|h <;> linarith
  have hv : v=2160 := by rw [hx'] at h1; norm_num at h1; exact h1
  norm_num [hx',hv]
#print axioms classify
end LeanMathProofs.Range1351_1400.N1382
