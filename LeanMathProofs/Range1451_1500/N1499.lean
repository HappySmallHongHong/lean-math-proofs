import Mathlib

/-! Derived estimator (not exact finite-window Hawkes moment law): the moment-ratio proxy is nonnegative when variance≥mean and recovers a parameter under the ideal ratio.
Source: https://arxiv.org/pdf/1403.5227#page=3 (Hardiman–Bouchaud Eq7). -/
namespace LeanMathProofs.Range1451_1500.N1499

noncomputable def estimate (mean variance : ℝ) := 1-Real.sqrt (mean/variance)
theorem estimator_nonnegative (m v : ℝ) (hm : 0 < m) (hv : m ≤ v) :
    0 ≤ estimate m v ∧ estimate m v < 1 := by
  have hv0 : 0 < v := lt_of_lt_of_le hm hv
  have E : m/v ≤ 1 := (div_le_iff₀ hv0).2 (by simpa using hv)
  have S := Real.sqrt_le_sqrt E
  have P : 0 < Real.sqrt (m/v) := Real.sqrt_pos.2 (div_pos hm hv0)
  unfold estimate
  rw [Real.sqrt_one] at S
  exact ⟨by linarith,by linarith⟩
theorem ideal_ratio_recovery (m n : ℝ) (hm : 0 < m) (hn : n < 1) :
    estimate m (m/(1-n)^2) = n := by
  have P : 0 < 1-n := by linarith
  have E : m/(m/(1-n)^2) = (1-n)^2 := by field_simp
  unfold estimate
  rw [E,Real.sqrt_sq P.le]
  ring
#print axioms estimator_nonnegative
#print axioms ideal_ratio_recovery

end LeanMathProofs.Range1451_1500.N1499
