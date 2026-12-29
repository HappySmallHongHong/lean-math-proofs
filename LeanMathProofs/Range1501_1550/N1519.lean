import Mathlib

/-! Finite probability-space version of e-value weighted arithmetic merging under arbitrary dependence, including normalized bound.
Source: https://arxiv.org/abs/1912.06116 (e-merging arithmetic average; weighted finite extension). -/
namespace LeanMathProofs.Range1501_1550.N1519

open scoped BigOperators
noncomputable def expectation {Ω : Type*} (s : Finset Ω) (p e : Ω → ℝ) := ∑ x ∈ s, p x * e x
theorem weighted_merge {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (p : Ω → ℝ) (w : ι → ℝ) (e : ι → Ω → ℝ)
    (_hp : ∀ x ∈ s, 0 ≤ p x) (hw : ∀ i ∈ t, 0 ≤ w i)
    (he : ∀ i ∈ t, ∀ x ∈ s, 0 ≤ e i x)
    (hE : ∀ i ∈ t, expectation s p (e i) ≤ 1) (hW : ∑ i ∈ t, w i = 1) :
    (∀ x ∈ s, 0 ≤ ∑ i ∈ t, w i*e i x) ∧
      expectation s p (fun x => ∑ i ∈ t, w i*e i x) ≤ 1 := by
  constructor
  · intro x hx
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (he i hi x hx))
  · unfold expectation
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ i ∈ t, ∑ x ∈ s, p x * (w i * e i x)) = ∑ i ∈ t, w i * expectation s p (e i) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold expectation
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ ≤ ∑ i ∈ t, w i := Finset.sum_le_sum fun i hi => by
        simpa using mul_le_mul_of_nonneg_left (hE i hi) (hw i hi)
      _ = 1 := hW
#print axioms weighted_merge

end LeanMathProofs.Range1501_1550.N1519
