import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0765
open Real
theorem solution (x : ℝ) :
    (3:ℝ)^(x+2)+(2:ℝ)^(x+2)+(2:ℝ)^x=(2:ℝ)^(x+5)+(3:ℝ)^x ↔ x=3 := by
  constructor
  · intro h
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_add (by norm_num : (0:ℝ)<2)] at h
    norm_num at h
    have he : (3/2:ℝ)^x=(3/2:ℝ)^(3:ℝ) := by
      rw [Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
      apply (div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) x))).mpr
      linarith
    exact (Real.rpow_right_inj (by norm_num : (0:ℝ)<3/2) (by norm_num)).mp he
  · rintro rfl
    norm_num
#print axioms solution
end LeanMathProofs.Range0751_0800.N0765
