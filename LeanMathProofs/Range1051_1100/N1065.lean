import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
/- Furuichi–Minculete–Moradi, JMI17 (2023), Theorem 2.3 p782 Eq(11).
 DOI 10.7153/jmi-2023-17-50. C_f,ν(t,1) and C_f,1/2(t,1) are represented
 via Lemma2.1 Eq(8). Nonnegative integrable f suffices, no convexity needed. -/
namespace LeanMathProofs.Range1051_1100.N1065
open MeasureTheory Set intervalIntegral
noncomputable def C (f:ℝ→ℝ) (t ν:ℝ):ℝ :=
  ((1-ν)/ν*(∫ x in t..(1-ν)*t+ν, f x)+ν/(1-ν)*(∫ x in ((1-ν)*t+ν)..1, f x))/(1-t)
noncomputable def Cmid (f:ℝ→ℝ) (t:ℝ):ℝ := (∫ x in t..1, f x)/(1-t)
theorem solution (f:ℝ→ℝ) (t ν:ℝ) (ht1:t≠1) (hν:ν∈Ioo (0:ℝ) 1)
    (hf:∀ x∈uIcc t 1,0≤f x)
    (h1:IntervalIntegrable f volume t ((1-ν)*t+ν))
    (h2:IntervalIntegrable f volume ((1-ν)*t+ν) 1):
    min ((1-ν)/ν) (ν/(1-ν))*Cmid f t≤C f t ν ∧
    C f t ν≤max ((1-ν)/ν) (ν/(1-ν))*Cmid f t := by
  let m:=(1-ν)*t+ν
  let A:=(∫ x in t..m,f x)/(1-t)
  let B:=(∫ x in m..1,f x)/(1-t)
  have E:Cmid f t=A+B:=by
    unfold Cmid A B m
    rw [←add_div,integral_add_adjacent_intervals h1 h2]
  have F:C f t ν=((1-ν)/ν)*A+(ν/(1-ν))*B:=by unfold C A B m;ring
  have hA:0≤A:=by
    unfold A
    rcases lt_or_gt_of_ne ht1 with h|h
    · apply div_nonneg _ (by linarith)
      apply intervalIntegral.integral_nonneg (by dsimp [m];nlinarith [mul_nonneg hν.1.le (sub_nonneg.mpr h.le)])
      intro x hx
      apply hf
      rw [uIcc_of_le h.le]
      exact ⟨hx.1,by dsimp [m] at hx; nlinarith [hx.2,mul_nonneg (sub_nonneg.mpr hν.2.le) (sub_nonneg.mpr h.le)]⟩
    · apply div_nonneg_of_nonpos _ (by linarith)
      rw [integral_symm]
      apply neg_nonpos.mpr
      apply intervalIntegral.integral_nonneg (by dsimp [m];nlinarith [mul_nonneg hν.1.le (sub_nonneg.mpr h.le)])
      intro x hx
      apply hf
      rw [uIcc_of_ge h.le]
      exact ⟨by dsimp [m] at hx;nlinarith [hx.1,mul_nonneg (sub_nonneg.mpr hν.2.le) (sub_nonneg.mpr h.le)],hx.2⟩
  have hB:0≤B:=by
    unfold B
    rcases lt_or_gt_of_ne ht1 with h|h
    · apply div_nonneg _ (by linarith)
      apply intervalIntegral.integral_nonneg (by dsimp [m];nlinarith [mul_nonneg (sub_nonneg.mpr hν.2.le) (sub_nonneg.mpr h.le)])
      intro x hx
      apply hf
      rw [uIcc_of_le h.le]
      exact ⟨by dsimp [m] at hx;nlinarith [hx.1,mul_nonneg hν.1.le (sub_nonneg.mpr h.le)],hx.2⟩
    · apply div_nonneg_of_nonpos _ (by linarith)
      rw [integral_symm]
      apply neg_nonpos.mpr
      apply intervalIntegral.integral_nonneg (by dsimp [m];nlinarith [mul_nonneg (sub_nonneg.mpr hν.2.le) (sub_nonneg.mpr h.le)])
      intro x hx
      apply hf
      rw [uIcc_of_ge h.le]
      exact ⟨hx.1,by dsimp [m] at hx;nlinarith [hx.2,mul_nonneg hν.1.le (sub_nonneg.mpr h.le)]⟩
  rw [E,F,mul_add,mul_add]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hA)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB),
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)⟩
#print axioms solution
end LeanMathProofs.Range1051_1100.N1065
