import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1544

-- Bickle, DML 18 (2026), Lemma 2.2 scalar edge-transfer estimate.
theorem imbalanceTransfer (u v w : ℝ) (huv:v≤u) (huw:w≤u) :
    u+(u+1-w-|v-w|)-(v-1)=2*u-2*max v w+2 ∧ 0<u+(u+1-w-|v-w|)-(v-1) := by
  rcases le_total v w with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
    constructor <;> linarith

#print axioms imbalanceTransfer

end LeanMathProofs.Range1501_1550.N1544
