import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1631

def corrected (m l : ℝ) : ℝ :=
  if 1/m < l then (m/(m-1)*(l-1/m))^2 else 0
theorem threshold_exact (m l : ℝ) (hm : 1 < m) :
    corrected m l=0 ↔ l ≤ 1/m := by
  unfold corrected
  split_ifs with h
  · have hp : 0 < m/(m-1)*(l-1/m) := mul_pos (div_pos (by linarith) (sub_pos.2 hm)) (sub_pos.2 h)
    have hsq : 0 < (m/(m-1)*(l-1/m))^2 := sq_pos_of_pos hp
    constructor
    · intro h0; linarith
    · intro hh; exfalso; linarith
  · exact ⟨fun _ => le_of_not_gt h,fun _ => rfl⟩
theorem correction_range (m l : ℝ) (hm : 1 < m) (hl : l ≤ 1) :
    0 ≤ corrected m l ∧ corrected m l ≤ 1 := by
  unfold corrected
  split_ifs with h
  · have hm0 : 0 < m := by linarith
    have hd : 0 < m-1 := sub_pos.2 hm
    have hf : 0 ≤ m/(m-1) := div_nonneg (le_of_lt hm0) (le_of_lt hd)
    have hp : 0 ≤ m/(m-1)*(l-1/m) := mul_nonneg hf (sub_nonneg.2 (le_of_lt h))
    have hmax : m/(m-1)*(l-1/m) ≤ m/(m-1)*(1-1/m) :=
      mul_le_mul_of_nonneg_left (by linarith) hf
    have heq : m/(m-1)*(1-1/m)=1 := by field_simp [ne_of_gt hm0,ne_of_gt hd]
    rw [heq] at hmax
    constructor
    · positivity
    · nlinarith [mul_nonneg hp (sub_nonneg.mpr hmax)]
  · norm_num
#print axioms threshold_exact
#print axioms correction_range
end LeanMathProofs.Range1601_1650.N1631
