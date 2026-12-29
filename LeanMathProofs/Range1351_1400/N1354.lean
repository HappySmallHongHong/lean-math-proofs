import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1354
/-! UKMT Cayley2026 Q3. Rhombus side x, adjacent sides of parallelogram x,y; collinear segment AF=z; outer trapezium perimeter 1.1×4x, parallelogram perimeter 0.9×4x. Metric model: B relative A=(u,v), F=(z,0), |AB|=y and |BF|=x.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3 -/
theorem rectangle (x y z u v : ℝ) (hx : 0<x)
    (hp : 10*(3*x+y+z)=44*x) (hq : 10*(2*x+2*y)=36*x)
    (hab : u^2+v^2=y^2) (hbf : (u-z)^2+v^2=x^2) :
    5*y=4*x ∧ 5*z=3*x ∧ u=0 := by
  have hy : y=4*x/5 := by linarith
  have hz : z=3*x/5 := by linarith
  rw [hy] at hab
  rw [hz] at hbf
  have hp : x*u=0 := by nlinarith only [hab,hbf]
  exact ⟨by linarith,by linarith,(mul_eq_zero.mp hp).resolve_left (ne_of_gt hx)⟩
#print axioms rectangle
end LeanMathProofs.Range1351_1400.N1354
