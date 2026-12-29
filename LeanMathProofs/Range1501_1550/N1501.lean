import Mathlib

/-! Rank-one centered feature matrices: formula reduces to squared normalized correlation, and independent nonzero rescalings preserve CKA.
Source: https://proceedings.mlr.press/v97/kornblith19a/kornblith19a.pdf (§3 linear CKA). -/
namespace LeanMathProofs.Range1501_1550.N1501

open scoped BigOperators
noncomputable def cka {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :=
  (∑ i ∈ s, x i*y i)^2 / ((∑ i ∈ s, x i^2)*(∑ i ∈ s, y i^2))
theorem scale_invariance {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    cka s (fun i => a*x i) (fun i => b*y i) = cka s x y := by
  unfold cka
  have E1 : (∑ i ∈ s, (a*x i)*(b*y i)) = (a*b)*(∑ i ∈ s, x i*y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have E2 (z : ι → ℝ) (c : ℝ) : (∑ i ∈ s, (c*z i)^2) = c^2*(∑ i ∈ s, z i^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E1,E2,E2]
  by_cases hx : (∑ i ∈ s, x i^2) = 0
  · simp [hx]
  by_cases hy : (∑ i ∈ s, y i^2) = 0
  · simp [hy]
  field_simp
  ring
theorem rank_one_gram {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i*x j)*(y i*y j)) = (∑ i ∈ s, x i*y i)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem gram_cka {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : 0 ≤ ∑ i ∈ s, x i*x i) (hy : 0 ≤ ∑ i ∈ s, y i*y i) :
    (∑ i ∈ s, ∑ j ∈ s, (x i*x j)*(y i*y j)) /
      (Real.sqrt (∑ i ∈ s, ∑ j ∈ s, (x i*x j)*(x i*x j)) *
       Real.sqrt (∑ i ∈ s, ∑ j ∈ s, (y i*y j)*(y i*y j))) = cka s x y := by
  rw [rank_one_gram,rank_one_gram,rank_one_gram,Real.sqrt_sq hx,Real.sqrt_sq hy]
  unfold cka
  simp only [pow_two]
#print axioms rank_one_gram
#print axioms gram_cka
#print axioms scale_invariance

end LeanMathProofs.Range1501_1550.N1501
