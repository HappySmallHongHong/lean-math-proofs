import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1626

def affinity (j a b : ℝ) := j/Real.sqrt (a*b)-1/(2*Real.sqrt b)
theorem upper_bound_ordered (j a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hj : j ≤ a) :
    affinity j a b ≤ 1-1/(2*Real.sqrt b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have habp : 0 < a*b := mul_pos ha hb
  have hs : 0 < Real.sqrt (a*b) := Real.sqrt_pos.2 habp
  have hss := Real.sq_sqrt (le_of_lt habp)
  have hab2 : a*a ≤ a*b := mul_le_mul_of_nonneg_left hab (le_of_lt ha)
  have hroot : a ≤ Real.sqrt (a*b) := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (add_pos ha hs)
    nlinarith
  have hd : j/Real.sqrt (a*b) ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
  unfold affinity
  linarith
theorem absence_penalty (a b : ℝ) (hb : 0 < b) :
    affinity 0 a b < 0 := by
  unfold affinity
  simp only [zero_div,zero_sub,neg_lt_zero]
  positivity
#print axioms upper_bound_ordered
#print axioms absence_penalty
end LeanMathProofs.Range1601_1650.N1626
