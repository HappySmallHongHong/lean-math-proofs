import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0451_0500.N0455
theorem solution (x y : ℝ) (h1 : 3*Real.sin x+4*Real.cos y=5)
    (h2 : 4*Real.sin y+3*Real.cos x=2) : Real.sin (x+y)=1/6 := by
  rw [Real.sin_add]
  have h3 := Real.sin_sq_add_cos_sq x
  have h4 := Real.sin_sq_add_cos_sq y
  have h5 : (3*Real.sin x+4*Real.cos y)^2=25 := by rw [h1]; norm_num
  have h6 : (4*Real.sin y+3*Real.cos x)^2=4 := by rw [h2]; norm_num
  nlinarith only [h3,h4,h5,h6]
#print axioms solution
end LeanMathProofs.Range0451_0500.N0455
