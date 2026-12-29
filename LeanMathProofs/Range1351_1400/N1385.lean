import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1385
/-! UKMT Maclaurin2026 Q5. Isosceles trapezium normalized AE=1, ED=7, BC=9, EB=3, AB=k. A=(0,0), E=(1,0), D=(8,0), B=(u,h), C=(u+9,h).
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Maclaurin_Paper_2026.pdf#page=3 -/
theorem classify (u h k : ℝ) (hk : 0<k)
    (hiso : u^2+h^2=(u+9-8)^2+h^2)
    (heb : (u-1)^2+h^2=3^2)
    (hab : u^2+h^2=k^2) :
    k=Real.sqrt 7 := by
  have hu : u=-(1/2) := by nlinarith only [hiso]
  rw [hu] at heb hab
  have hk2 : k^2=7 := by nlinarith only [heb,hab]
  have hs := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  have hp := Real.sqrt_nonneg 7
  have hf : (k-Real.sqrt 7)*(k+Real.sqrt 7)=0 := by nlinarith only [hk2,hs]
  rcases mul_eq_zero.mp hf with h0|h0 <;> linarith
#print axioms classify
end LeanMathProofs.Range1351_1400.N1385
