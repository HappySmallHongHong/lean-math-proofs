import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1371
-- INTEGERS 26 (2026) A140, Lemma 1, exact numerical step.
theorem solution (d R b : ℝ) (hd : 0<d) (hDR : d<R) (hRb : R<b)
    (hb : b≤2*d) : R-d<d ∧ R-d≤2*R*Real.log (b/d) := by
  have hR : 0<R := lt_trans hd hDR
  constructor
  · linarith
  · have hb0 : 0<b := lt_trans hR hRb
    have hx : 0<d/b := div_pos hd hb0
    have H := Real.log_le_sub_one_of_pos hx
    have hid : Real.log (d/b) = -Real.log (b/d) := by
      rw [Real.log_div hd.ne' hb0.ne',Real.log_div hb0.ne' hd.ne']
      ring
    rw [hid] at H
    have hb0 : 0<b := lt_trans hR hRb
    have hlog : (b-d)/b≤Real.log (b/d) := by rw [sub_div,div_self hb0.ne']; linarith
    have HH := mul_le_mul_of_nonneg_left hlog (show 0≤2*R by positivity)
    have H1 : R-d≤2*R*((b-d)/b) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hb0).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr hDR).le,
       mul_nonneg (sub_pos.mpr hRb).le hR.le, mul_nonneg (sub_pos.mpr hDR).le hR.le]
    exact H1.trans HH
#print axioms solution
end LeanMathProofs.Range1351_1400.N1371
