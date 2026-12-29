import Mathlib
namespace LeanMathProofs.Range1651_1700.N1684
noncomputable section
open scoped BigOperators

def pda (x μ : ℝ) := max 0 (x-μ)/μ
def nda (x μ : ℝ) := max 0 (μ-x)/μ

theorem sign_identity (x μ : ℝ) : pda x μ - nda x μ = (x-μ)/μ := by
  unfold pda nda
  rw [←sub_div]
  congr 1
  by_cases h : μ ≤ x
  · rw [max_eq_right (by linarith : 0≤x-μ), max_eq_left (by linarith : μ-x≤0)]
    ring
  · rw [max_eq_left (by linarith : x-μ≤0), max_eq_right (by linarith : 0≤μ-x)]
    ring

theorem deviation_balance {ι : Type*} (s : Finset ι) (x : ι → ℝ) (μ : ℝ)
    (hm : ∑ i ∈ s,x i = (s.card:ℝ)*μ) :
    ∑ i ∈ s,pda (x i) μ = ∑ i ∈ s,nda (x i) μ := by
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [sign_identity,sub_div,Finset.sum_sub_distrib,←Finset.sum_div,hm]
  simp [Finset.sum_const,nsmul_eq_mul]
  
theorem scale (x μ t : ℝ) (ht : 0 < t) :
    pda (t*x) (t*μ)=pda x μ ∧ nda (t*x) (t*μ)=nda x μ := by
  unfold pda nda
  have hs : t*x-t*μ=t*(x-μ) := by ring
  have hv : t*μ-t*x=t*(μ-x) := by ring
  rw [hs,hv]
  by_cases h : μ=0
  · simp [h]
  · constructor
    · rw [show max 0 (t*(x-μ))=t*max 0 (x-μ) by rw [mul_max_of_nonneg _ _ ht.le,mul_zero]]
      exact mul_div_mul_left _ _ (ne_of_gt ht)
    · rw [show max 0 (t*(μ-x))=t*max 0 (μ-x) by rw [mul_max_of_nonneg _ _ ht.le,mul_zero]]
      exact mul_div_mul_left _ _ (ne_of_gt ht)

theorem witness : pda 3 2=1/2 ∧ nda 1 2=1/2 ∧ pda 1 2=0 ∧ nda 3 2=0 := by
  norm_num [pda,nda]
#print axioms sign_identity
#print axioms deviation_balance
#print axioms scale
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1684
