import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1633

def efron (w u v : ℝ) := 1-(w*(1-u)^2+(1-w)*v^2)/(w*(1-w))
theorem intercept_only_zero (w : ℝ) (hw : 0 < w) (h1 : w < 1) :
    efron w w w=0 := by
  unfold efron
  field_simp [ne_of_gt hw,ne_of_gt (sub_pos.2 h1)]
  ring
theorem perfect_and_reversed (w : ℝ) (hw : 0 < w) (h1 : w < 1) :
    efron w 1 0=1 ∧ efron w 0 1 < 0 := by
  have hd : 0 < w*(1-w) := mul_pos hw (sub_pos.2 h1)
  constructor
  · simp [efron]
  · have hb : w*(1-w)<1 := by nlinarith [sq_nonneg (w-1/2)]
    have ht : 1 < 1/(w*(1-w)) := (lt_div_iff₀ hd).2 (by linarith)
    simp only [efron, sub_zero, one_pow, mul_one, add_sub_cancel]
    linarith
theorem score_upper_bound (w u v : ℝ) (hw : 0 < w) (h1 : w < 1) : efron w u v ≤ 1 := by
  have h : 0 ≤ (w*(1-u)^2+(1-w)*v^2)/(w*(1-w)) := div_nonneg (add_nonneg (mul_nonneg (le_of_lt hw) (sq_nonneg _)) (mul_nonneg (sub_nonneg.2 (le_of_lt h1)) (sq_nonneg _))) (mul_nonneg (le_of_lt hw) (sub_nonneg.2 (le_of_lt h1)))
  unfold efron
  linarith
#print axioms intercept_only_zero
#print axioms perfect_and_reversed
#print axioms score_upper_bound
end LeanMathProofs.Range1601_1650.N1633
