import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1331
/-! UKMT Maclaurin2023 question 3. Square side s; X on DA; circle centre midpoint of CX, tangent to AB. Coordinates A=(0,0),B=(s,0),D=(0,s),C=(s,s),X=(0,x). Radius squared from diameter equals squared center height.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2023_Paper-3.pdf#page=3 -/
theorem ratio (s x : ℝ) (_hs : 0<s) (hx : 0<x) (hx' : x<s)
    (ht : s^2+(s-x)^2=(s+x)^2) :
    x/(s-x)=1/3 := by
  have hz : s*(s-4*x)=0 := by nlinarith only [ht]
  have hlin : s=4*x := by
    rcases mul_eq_zero.mp hz with hz|hz <;> linarith
  apply (div_eq_iff (by linarith : s-x≠0)).2
  linarith
#print axioms ratio
end LeanMathProofs.Range1301_1350.N1331
