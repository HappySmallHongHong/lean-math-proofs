import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1384
/-! UKMT Maclaurin2026 Q2. Unit square with right triangle of perpendicular legs x<y cut off. Remaining area and perimeter each 29/30 of original. z denotes hypotenuse.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Maclaurin_Paper_2026.pdf#page=3 -/
theorem classify (x y z : ℝ) (hx : 0<x) (hxy : x<y)
    (ha : 1-x*y/2=29/30) (hp : 4-x-y+z=4*(29/30))
    (hz : z^2=x^2+y^2) :
    x=1/6 ∧ y=2/5 ∧ z=13/30 := by
  have hp' : z=x+y-2/15 := by linarith
  rw [hp'] at hz
  have hs : x+y=17/30 := by nlinarith only [ha,hz]
  have hy : y=17/30-x := by linarith
  rw [hy] at ha
  have hf : (x-1/6)*(x-2/5)=0 := by nlinarith only [ha]
  rcases mul_eq_zero.mp hf with h|h
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exfalso; linarith
#print axioms classify
end LeanMathProofs.Range1351_1400.N1384
