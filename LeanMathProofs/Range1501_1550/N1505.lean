import Mathlib
/-! Lin et al., Focal Loss for Dense Object Detection (2017), Eq4 and gamma=2 bound, p3.
Source: https://arxiv.org/pdf/1708.02002#page=3 -/
namespace LeanMathProofs.Range1501_1550.N1505
noncomputable def ce (p : ℝ) := -Real.log p
noncomputable def focal (p : ℝ) := (1-p)^2*ce p
theorem hard_example_lower_bound (p : ℝ) (hp : 0 < p) (h : p ≤ 1/2) :
    ce p/4 ≤ focal p ∧ focal p ≤ ce p := by
  have hlog : 0 ≤ ce p := by unfold ce; exact neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith))
  have F1 : (1:ℝ)/4 ≤ (1-p)^2 := by nlinarith [mul_nonneg (show 0 ≤ (1/2:ℝ)-p by linarith) (show 0 ≤ 3/2-p by linarith)]
  have F2 : (1-p)^2 ≤ 1 := by nlinarith [mul_nonneg hp.le (show 0 ≤ 2-p by linarith)]
  unfold focal
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right F1 hlog]
  · simpa using mul_le_mul_of_nonneg_right F2 hlog
theorem easy_example_upper (p : ℝ) (hp : 1/2 ≤ p) (hp1 : p ≤ 1) : focal p ≤ ce p/4 := by
  have hlog : 0 ≤ ce p := by unfold ce; exact neg_nonneg.mpr (Real.log_nonpos (by linarith) hp1)
  have F : (1-p)^2 ≤ (1:ℝ)/4 := by nlinarith [mul_nonneg (show 0 ≤ p-1/2 by linarith) (show 0 ≤ 3/2-p by linarith)]
  unfold focal
  nlinarith [mul_le_mul_of_nonneg_right F hlog]
#print axioms hard_example_lower_bound
#print axioms easy_example_upper
end LeanMathProofs.Range1501_1550.N1505
