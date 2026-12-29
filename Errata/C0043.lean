import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- Pasupuleti, BVP 148 (2026), Theorem 2.3 and Remark 2.4.
Harmonic mean of positive reals lies above the smaller one, not below.
The weighted balancing identity remains valid. -/
namespace LeanMathProofs.Corrections.C0043
noncomputable def H (a b : ℝ) : ℝ := 2*a*b/(a+b)
noncomputable def weight (a b : ℝ) : ℝ := b/(a+b)
def combination (a b w : ℝ) : ℝ := w*a+(1-w)*b

theorem exact_counterexample : H 1 2 = (4:ℝ)/3 ∧ min (1:ℝ) 2 < H 1 2 := by
  norm_num [H, min_def]

theorem balance (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0 < weight a b ∧ weight a b < 1 ∧ combination a b (weight a b) = H a b := by
  have hd : 0 < a+b := by linarith
  refine ⟨div_pos hb hd,(div_lt_one hd).2 (by linarith),?_⟩
  unfold combination weight H
  field_simp
  ring

theorem diff_from_balance (a b w : ℝ) (ha : 0<a) (hb : 0<b) :
    combination a b w - H a b = (w-weight a b)*(a-b) := by
  have he := (balance a b ha hb).2.2
  rw [← he]
  unfold combination
  ring

theorem weight_comparison (a b w : ℝ) (ha : 0<a) (hb : 0<b) :
    H a b ≤ combination a b w ↔ 0 ≤ (w-weight a b)*(a-b) := by
  rw [← diff_from_balance a b w ha hb]
  exact sub_nonneg.symm

theorem bounds (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    min a b ≤ H a b ∧ H a b ≤ max a b := by
  have hd : 0 < a+b := by linarith
  unfold H
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab,max_eq_right hab]
    exact ⟨(le_div_iff₀ hd).2 (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]),
      (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hab)])⟩
  · rw [min_eq_right hba,max_eq_left hba]
    exact ⟨(le_div_iff₀ hd).2 (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hba)]),
      (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hba)])⟩

theorem strict_bounds (a b : ℝ) (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    min a b < H a b ∧ H a b < max a b := by
  have hd : 0 < a+b := by linarith
  unfold H
  rcases lt_or_gt_of_ne hne with hab|hba
  · rw [min_eq_left hab.le,max_eq_right hab.le]
    exact ⟨(lt_div_iff₀ hd).2 (by nlinarith [mul_pos ha (sub_pos.mpr hab)]),
      (div_lt_iff₀ hd).2 (by nlinarith [mul_pos hb (sub_pos.mpr hab)])⟩
  · rw [min_eq_right hba.le,max_eq_left hba.le]
    exact ⟨(lt_div_iff₀ hd).2 (by nlinarith [mul_pos hb (sub_pos.mpr hba)]),
      (div_lt_iff₀ hd).2 (by nlinarith [mul_pos ha (sub_pos.mpr hba)])⟩

theorem min_is_infimum (a b w : ℝ) (hw : 0≤w) (hw1 : w≤1) :
    min a b ≤ combination a b w := by
  unfold combination
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hab)]
  · rw [min_eq_right hba]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hba)]

theorem endpoints (a b : ℝ) : combination a b 0=b ∧ combination a b 1=a := by
  simp [combination]

#print axioms exact_counterexample
#print axioms balance
#print axioms diff_from_balance
#print axioms weight_comparison
#print axioms bounds
#print axioms strict_bounds
#print axioms min_is_infimum
#print axioms endpoints
end LeanMathProofs.Corrections.C0043
