import Mathlib

/-! Finite confusion-cardinality formulation: loss conversion and factor-two approximation, including zero-overlap but nonempty union.
Source: https://arxiv.org/pdf/2010.13499#page=4 (Eq7; Proposition II.1). -/
namespace LeanMathProofs.Range1451_1500.N1492

noncomputable def dice (a b c : ℝ) := 2*a/(2*a+b+c)
noncomputable def jaccard (a b c : ℝ) := a/(a+b+c)
theorem loss_equivalence (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 0 < a+b+c) :
    1-jaccard a b c = 2*(1-dice a b c)/(2-dice a b c) ∧
    1-dice a b c ≤ 1-jaccard a b c ∧ 1-jaccard a b c ≤ 2*(1-dice a b c) := by
  have D : 0 < 2*a+b+c := by linarith
  have J : 0 < 2-dice a b c := by
    unfold dice
    have HH : 2*a/(2*a+b+c) ≤ 1 := (div_le_iff₀ D).2 (by linarith)
    linarith
  constructor
  · unfold jaccard dice at *
    have A : 2-2*a/(2*a+b+c) = 2*(a+b+c)/(2*a+b+c) := by field_simp; ring
    rw [A]
    field_simp [ne_of_gt h, ne_of_gt D]
    ring
  constructor
  · have h1 : jaccard a b c ≤ dice a b c := by
      unfold jaccard dice
      apply (div_le_div_iff₀ h D).2
      nlinarith [mul_nonneg ha hb,mul_nonneg ha hc]
    linarith
  · have h2 : 1-jaccard a b c = (b+c)/(a+b+c) := by unfold jaccard; field_simp; ring
    have h3 : 1-dice a b c = (b+c)/(2*a+b+c) := by unfold dice; field_simp; ring
    rw [h2,h3]
    calc
      _ ≤ (2*(b+c))/(2*a+b+c) := (div_le_div_iff₀ h D).2 (by nlinarith [sq_nonneg (b+c)])
      _ = _ := by ring
#print axioms loss_equivalence

end LeanMathProofs.Range1451_1500.N1492
