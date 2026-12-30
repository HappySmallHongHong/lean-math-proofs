import Mathlib

/- JohnsonTrophicGapDAG — Johnson et al arXiv1404.7728 trophic level equation/noncoherence q²
Finite incoming level-gap balance and mean-square variance identity; actual chain and shortcut gap values; no ecological prediction.
https://arxiv.org/pdf/1404.7728 -/
namespace LeanMathProofs.Range1901_1950.N1948
theorem incoming_balance {n : ℕ} (p : Fin n → ℝ) (s : ℝ) (hn : 0 < n)
    (hs : s=1+(∑ i,p i)/(n:ℝ)) : ∑ i, (s-p i)=(n:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib]
  simp
  rw [hs]
  field_simp
theorem variance_identity {n : ℕ} (d : Fin n → ℝ) (hn : 0 < n) (hs : ∑ i,d i=(n:ℝ)) :
    (∑ i,d i^2)/(n:ℝ)-1=(∑ i,(d i-1)^2)/(n:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h : (∑ i,(d i-1)^2)=∑ i,(d i^2-2*d i+1) := by congr 1; funext i; ring
  rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hs]
  simp
  field_simp
  ring
theorem toy_dags : (2:ℝ)=1+1 ∧ (3:ℝ)=1+2 ∧ (5/2:ℝ)=1+(1+2)/2 ∧
    (((2-1:ℝ)^2+(3-2)^2)/2-1)=0 ∧
    (((2-1:ℝ)^2+(5/2-2)^2+(5/2-1)^2)/3-1)=1/6 := by norm_num
theorem nonnegative {n : ℕ} (d : Fin n → ℝ) (hn : 0 < n) (hs : ∑ i,d i=(n:ℝ)) :
    0 ≤ (∑ i,d i^2)/(n:ℝ)-1 := by
  rw [variance_identity d hn hs]
  positivity
#print axioms nonnegative
#print axioms incoming_balance
#print axioms variance_identity
#print axioms toy_dags
end LeanMathProofs.Range1901_1950.N1948
