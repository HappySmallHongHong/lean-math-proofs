import Mathlib

namespace LeanMathProofs.Range1451_1500.N1472

theorem function_at_six (f : ℝ → ℝ) (h1 : f 1=1)
    (h2 : ∀ x, f (2*x)=4*f x+6)
    (h3 : ∀ x, f (x+2)=f x+12*x+12) :
    f 6=106 := by
  have h := h3 1
  norm_num at h
  have h' := h2 3
  norm_num at h'
  linarith
theorem function_witness :
    (fun x : ℝ => 3*x^2-2) 1=1 ∧
    (∀ x : ℝ, 3*(2*x)^2-2=4*(3*x^2-2)+6) ∧
    (∀ x : ℝ, 3*(x+2)^2-2=3*x^2-2+12*x+12) := by
  constructor
  · norm_num
  constructor <;> intro x <;> ring

#print axioms function_at_six
#print axioms function_witness

end LeanMathProofs.Range1451_1500.N1472
