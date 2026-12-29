import Mathlib

/-! Nonnegative smoothing spectrum: effective degrees of freedom monotonicity, strict if positive spectrum exists.
Source: https://www.stat.cmu.edu/~ryantibs/statml/lectures/nonpar.pdf#page=22 (§5.1 p22). -/
namespace LeanMathProofs.Range1501_1550.N1515

open scoped BigOperators
noncomputable def df {ι : Type*} (s : Finset ι) (d : ι → ℝ) (l : ℝ) := ∑ i ∈ s, 1/(1+l*d i)
theorem df_zero {ι : Type*} (s : Finset ι) (d : ι → ℝ) : df s d 0 = s.card := by simp [df]
theorem df_antitone {ι : Type*} (s : Finset ι) (d : ι → ℝ) (a b : ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (ha : 0 ≤ a) (hab : a ≤ b) : df s d b ≤ df s d a := by
  apply Finset.sum_le_sum
  intro i hi
  have hdi := hd i hi
  have hb : 0 ≤ b := le_trans ha hab
  apply (div_le_div_iff₀ (by positivity) (by positivity : 0 < 1+a*d i)).2
  nlinarith [mul_le_mul_of_nonneg_right hab (hd i hi)]
theorem df_strict {ι : Type*} (s : Finset ι) (d : ι → ℝ) (a b : ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (ha : 0 ≤ a) (hab : a < b)
    (hex : ∃ i ∈ s, 0 < d i) : df s d b < df s d a := by
  apply Finset.sum_lt_sum
  · intro i hi
    have hdi := hd i hi
    have hb : 0 ≤ b := le_trans ha hab.le
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_right hab.le hdi])
  · obtain ⟨i,hi,hdi⟩ := hex
    refine ⟨i,hi,?_⟩
    have hb : 0 ≤ b := le_trans ha hab.le
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith [mul_lt_mul_of_pos_right hab hdi])
#print axioms df_zero
#print axioms df_antitone
#print axioms df_strict

end LeanMathProofs.Range1501_1550.N1515
