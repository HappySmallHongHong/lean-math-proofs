import Mathlib

/-! Exactly identical Gaussian experts: ungated PoE precision grows with multiplicity; normalized generalised PoE preserves prior precision and mean.
Source: https://proceedings.mlr.press/v37/deisenroth15.pdf#page=4 (§3.2.1–2 Eq8–11). -/
namespace LeanMathProofs.Range1451_1500.N1498

open scoped BigOperators
theorem identical_experts {ι : Type*} (s : Finset ι) (beta : ι → ℝ) (mu precision : ℝ)
    (hp : 0 < precision) (hw : ∑ i ∈ s, beta i = 1) :
    (∑ _i ∈ s, precision) = s.card * precision ∧
    (∑ i ∈ s, beta i*precision) = precision ∧
    (∑ i ∈ s, beta i*precision*mu)/(∑ i ∈ s, beta i*precision)=mu := by
  constructor
  · simp
  have H : (∑ i ∈ s, beta i*precision) = precision := by rw [← Finset.sum_mul, hw, one_mul]
  refine ⟨H,?_⟩
  rw [←Finset.sum_mul,H]
  field_simp
#print axioms identical_experts

end LeanMathProofs.Range1451_1500.N1498
