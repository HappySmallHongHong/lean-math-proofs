import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC 2024 Hypatia Q3(c). A=(0,0), B=(12,0), C=(12,12), D=(0,12),
E=(0,6). F=(f,f) is on BE; G=(g,g) is the second intersection of AC
and circle with center (6,3), radius squared 45. The area is the
absolute shoelace formula for polygon G,D,E,F. -/
namespace LeanMathProofs.Range0701_0750.N0723
noncomputable def area (f g : ℝ) : ℝ := |12*g + 0 + (0*f-6*f) + (f*g-g*f) - (g*0+12*0)|/2
theorem answer (f g : ℝ) (hf : f= -f/2+6) (hg : (g-6)^2+(g-3)^2=45)
    (hne : g≠0) : f=4 ∧ g=9 ∧ area f g=42 := by
  have h1 : f=4 := by linarith
  have he : g*(g-9)=0 := by nlinarith
  have h2 : g=9 := by rcases mul_eq_zero.mp he with h|h <;> [contradiction; linarith]
  subst f
  subst g
  norm_num [area]
#print axioms answer
end LeanMathProofs.Range0701_0750.N0723
