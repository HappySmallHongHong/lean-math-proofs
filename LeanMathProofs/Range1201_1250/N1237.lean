import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1237
/-! CMS COMC 1999 A6. Tangent quadrilateral with top base 3, height
4 (diameter of incircle radius 2), bottom base b and oblique side s.
Equal tangent lengths imply opposite sides' sums are equal. -/
theorem trapezoid (b s : ℝ) (tangent : 3+b=4+s)
    (right : s^2=(b-3)^2+4^2) :
    b=6 ∧ (3+b)*4/2=18 := by
  have hs : s=b-1 := by linarith
  rw [hs] at right
  have hb : b=6 := by nlinarith
  rw [hb]
  norm_num
#print axioms trapezoid
end LeanMathProofs.Range1201_1250.N1237
