import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1565

theorem pearsonEndpoint {ι : Type*} (s : Finset ι) (x e : ι → ℝ)
    (he : ∀ i ∈ s, e i ≠ 0) (hs : ∑ i ∈ s, x i = ∑ i ∈ s, e i) :
    ∑ i ∈ s, x i*(x i/e i-1) = ∑ i ∈ s, (x i-e i)^2/e i := by
  calc
    _ = ∑ i ∈ s, ((x i-e i)^2/e i+(x i-e i)) := by
      apply Finset.sum_congr rfl
      intro i hi; field_simp [he i hi]; ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, sub_self, add_zero]

theorem neymanEndpoint {ι : Type*} (s : Finset ι) (x e : ι → ℝ)
    (hx : ∀ i ∈ s, x i ≠ 0) (hs : ∑ i ∈ s, x i = ∑ i ∈ s, e i) :
    ∑ i ∈ s, x i*((e i/x i)^2-1) = ∑ i ∈ s, (x i-e i)^2/x i := by
  calc
    _ = ∑ i ∈ s, ((x i-e i)^2/x i+2*(e i-x i)) := by
      apply Finset.sum_congr rfl
      intro i hi; field_simp [hx i hi]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, sub_self, mul_zero, add_zero]
theorem divergenceNonnegative {ι : Type*} (s : Finset ι) (x e : ι → ℝ)
    (hx : ∀ i ∈ s, 0<x i) (he : ∀ i∈s, 0<e i) (hs : ∑ i ∈ s, x i = ∑ i ∈ s, e i) :
    0 ≤ ∑ i∈s, x i*(x i/e i-1) ∧ 0 ≤ ∑ i∈s, x i*((e i/x i)^2-1) := by
  rw [pearsonEndpoint s x e (fun i hi => (he i hi).ne') hs,
      neymanEndpoint s x e (fun i hi => (hx i hi).ne') hs]
  exact ⟨Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (he i hi).le,
    Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hx i hi).le⟩
#print axioms pearsonEndpoint
#print axioms neymanEndpoint
#print axioms divergenceNonnegative
end LeanMathProofs.Range1551_1600.N1565
