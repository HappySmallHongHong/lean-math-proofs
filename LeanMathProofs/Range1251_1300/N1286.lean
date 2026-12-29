import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1286
open scoped BigOperators
-- Albalahi et al. DML 16 (2025), Proposition 2.1(ii), bounds (2).
noncomputable def SO (a b : ℝ) := Real.sqrt (a^2+b^2)
theorem solution {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (δ Δ : ℝ)
    (hd : 0 < δ) (_hD : 0 < Δ)
    (ha : ∀ i ∈ s, δ ≤ a i) (hab : ∀ i ∈ s,a i ≤ b i)
    (hb : ∀ i ∈ s,b i ≤ Δ) :
    (∑ i∈s, SO (a i) (b i))/Δ ≤ ∑ i∈s, SO (a i) (b i)/a i ∧
    (∑ i∈s, SO (a i) (b i)/a i) ≤ (∑ i∈s, SO (a i) (b i))/δ := by
  simp only [Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (lt_of_lt_of_le hd (ha i hi))
      ((hab i hi).trans (hb i hi))
  · apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hd (ha i hi)
#print axioms solution
end LeanMathProofs.Range1251_1300.N1286
