import Mathlib

/- BergsmaCramerBias — rcompanion cramerV.r lines101–130 bias.correct branch (cites Bergsma 2013)
Bergsma bias-corrected squared Cramer V in valid three-by-three regime, bound and strict change under decreased finite-sample penalty; actual positive symmetric table replicated fourfold.
https://raw.githubusercontent.com/cran/rcompanion/master/R/cramerV.r -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1874
def corrected (p q : ℝ) := max 0 (p-q)/(2-q)
theorem correction_bound (p q : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) (hq : 0 < q) (hq2 : q < 2) :
 0 ≤ corrected p q ∧ corrected p q ≤ p/2 := by
 have hd : 0 < 2-q := by linarith
 unfold corrected
 constructor
 · positivity
 · rw [div_le_iff₀ hd]
   apply max_le
   · positivity
   · nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hp2)]
theorem replication_increases (p q r : ℝ) (hp : p < 2) (hrq : r < q) (hq : q < p) :
 corrected p q < corrected p r := by
 have hq2 : 0 < 2-q := by linarith
 have hr2 : 0 < 2-r := by linarith
 unfold corrected
 rw [max_eq_right (by linarith : 0 ≤ p-q),max_eq_right (by linarith : 0 ≤ p-r),div_lt_div_iff₀ hq2 hr2]
 nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hrq)]
def cell (i j : Fin 3) : ℝ := if i=j then 2 else 1
def phi (k : ℝ) := (∑ i : Fin 3, ∑ j : Fin 3, (k*cell i j-4*k/3)^2/(4*k/3))/(12*k)
theorem original_and_replication (k : ℝ) (hk : 0 < k) : phi k=1/8 := by
 unfold phi
 simp [Fin.sum_univ_three,cell]
 field_simp [ne_of_gt hk]; ring
theorem actual_correction : corrected (phi 1) (4/11)=0 ∧ corrected (phi 4) (4/47)=1/48 := by
 rw [original_and_replication 1 (by norm_num),original_and_replication 4 (by norm_num)]
 norm_num [corrected,max_def]
#print axioms correction_bound
#print axioms replication_increases
#print axioms original_and_replication
#print axioms actual_correction
end LeanMathProofs.Range1851_1900.N1874
