import Mathlib

namespace LeanMathProofs.Range1451_1500.N1479

-- Trapezoid height h and signed horizontal displacement u of the left side.
theorem height_and_area (u h : ℝ) (hh : 0<h)
    (ha : u^2+h^2=36) (hb : (10-u)^2+h^2=64) :
    u=18/5 ∧ h=24/5 ∧ (10+20)*h/2=72 := by
  have hu : u=18/5 := by nlinarith
  rw [hu] at ha
  have h0 : (h-24/5)*(h+24/5)=0 := by nlinarith
  have h' : h=24/5 := by rcases mul_eq_zero.mp h0 with h0|h0 <;> linarith
  exact ⟨hu,h',by rw [h']; norm_num⟩
theorem trapezoid_witness :
    (18/5:ℝ)^2+(24/5)^2=36 ∧ (10-18/5:ℝ)^2+(24/5)^2=64 := by norm_num

#print axioms height_and_area
#print axioms trapezoid_witness

end LeanMathProofs.Range1451_1500.N1479
