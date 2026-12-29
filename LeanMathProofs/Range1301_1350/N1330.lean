import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1330
/-! UKMT Maclaurin2023 question 1. Rigid plank against perpendicular wall/ground; first slip −8 cm height,+4 cm base; second −9 height,+3 base. Pythagorean model of three equal lengths.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2023_Paper-3.pdf#page=3 -/
theorem classify (a b L : ℝ) (hL : 0<L)
    (h1 : a^2+b^2=L^2)
    (h2 : (a-8)^2+(b+4)^2=L^2)
    (h3 : (a-17)^2+(b+7)^2=L^2) :
    a=33 ∧ b=56 ∧ L=65 := by
  have ha : a=33 := by nlinarith only [h1,h2,h3]
  have hb : b=56 := by nlinarith only [h1,h2,h3]
  rw [ha,hb] at h1
  have hp : (L-65)*(L+65)=0 := by nlinarith only [h1]
  refine ⟨ha,hb,?_⟩
  rcases mul_eq_zero.mp hp with h|h <;> linarith
#print axioms classify
end LeanMathProofs.Range1301_1350.N1330
