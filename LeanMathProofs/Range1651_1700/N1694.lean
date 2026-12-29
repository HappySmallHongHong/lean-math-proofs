import Mathlib
namespace LeanMathProofs.Range1651_1700.N1694
noncomputable section
open scoped BigOperators
def logmean (a b : ℝ) : ℝ := if a=b then a else (a-b)/(Real.log a-Real.log b)
theorem logmean_positive (a b : ℝ) (ha : 0<a) (hb : 0<b) : 0<logmean a b := by
  unfold logmean
  split_ifs with he
  · exact ha
  · rcases lt_or_gt_of_ne he with h|h
    · apply div_pos_of_neg_of_neg (sub_neg.mpr h)
      exact sub_neg.mpr (Real.strictMonoOn_log ha hb h)
    · apply div_pos (sub_pos.mpr h)
      exact sub_pos.mpr (Real.strictMonoOn_log hb ha h)
theorem logmean_symmetric (a b : ℝ) : logmean a b = logmean b a := by
  unfold logmean
  by_cases he : a=b
  · simp [he]
  · rw [if_neg he,if_neg (Ne.symm he)]
    rw [←neg_div_neg_eq]
    congr 1 <;> ring
def weight {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (i : ι) :=
  logmean (a i) (b i)/(∑ j ∈ s,logmean (a j) (b j))
theorem normalized {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hn : s.Nonempty)
    (ha : ∀ i ∈ s,0<a i) (hb : ∀ i ∈ s,0<b i) :
    ∑ i ∈ s,weight s a b i = 1 := by
  have hs : 0 < ∑ j ∈ s,logmean (a j) (b j) := Finset.sum_pos (fun j hj => logmean_positive _ _ (ha j hj) (hb j hj)) hn
  unfold weight
  rw [←Finset.sum_div]
  exact div_self (ne_of_gt hs)
def logIndex {ι : Type*} (s : Finset ι) (a b r : ι → ℝ) := ∑ i ∈ s,weight s a b i*Real.log (r i)
theorem uniform_exact {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (r : ℝ) (hr : 0<r) (hn : s.Nonempty)
    (ha : ∀ i ∈ s,0<a i) (hb : ∀ i ∈ s,0<b i) :
    Real.exp (logIndex s a b (fun _ => r)) = r := by
  unfold logIndex
  simp only
  rw [←Finset.sum_mul,normalized s a b hn ha hb,one_mul,Real.exp_log hr]
theorem witness : logmean 1 1 = 1 := by norm_num [logmean]
#print axioms logmean_positive
#print axioms logmean_symmetric
#print axioms normalized
#print axioms uniform_exact
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1694
