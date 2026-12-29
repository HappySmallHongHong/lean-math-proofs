import Mathlib

/- CMS CLMC2026 B2. Real exponential equation 4^x − 2^(x+2) = 12 yields 8^x = 216.
   Original real exponential expression (Real.rpow). -/

namespace LeanMathProofs.Range1601_1650.N1643
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem answer (x : ℝ) (h : (4:ℝ)^x - (2:ℝ)^(x+2)=12) : (8:ℝ)^x=216 := by
  have h4 : (4:ℝ)^x = ((2:ℝ)^x)^2 := by
    rw [show (4:ℝ)=2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    ring
  have h8 : (8:ℝ)^x = ((2:ℝ)^x)^3 := by
    rw [show (8:ℝ)=2*(2*2) by norm_num, Real.mul_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) (by norm_num)]
    ring
  rw [h4, Real.rpow_add (by norm_num : (0:ℝ)<2)] at h
  rw [show (2:ℝ)^(2:ℝ)=4 by norm_num] at h
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) x
  have hf : ((2:ℝ)^x-6)*((2:ℝ)^x+2)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with he|he
  · rw [h8, show (2:ℝ)^x=6 by linarith]; norm_num
  · linarith

#print axioms answer
end LeanMathProofs.Range1601_1650.N1643
