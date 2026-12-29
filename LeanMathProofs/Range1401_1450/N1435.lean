import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1435

def index (a b c : ℝ) := (a+b+c)^2/(3*(a^2+b^2+c^2))

 theorem range_and_equality (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < a^2+b^2+c^2) : 1/3 ≤ index a b c ∧ index a b c ≤ 1 ∧ (index a b c=1 ↔ a=b ∧ b=c) := by
  have hden : 0 < 3*(a^2+b^2+c^2) := by positivity
  unfold index
  refine ⟨(le_div_iff₀ hden).2 (by nlinarith [mul_nonneg ha hb,mul_nonneg hb hc,mul_nonneg ha hc]),(div_le_iff₀ hden).2 (by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]),?_⟩
  rw [div_eq_iff (ne_of_gt hden)]
  constructor
  · intro h
    constructor
    · by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (a-c),sq_nonneg (b-c)]
    · by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (a-b),sq_nonneg (a-c)]
  · rintro ⟨rfl,rfl⟩
    ring

 theorem edge_and_equal : index 1 0 0=1/3 ∧ index 2 2 2=1 ∧ index 1 2 3=6/7 := by
  norm_num [index]

#print axioms range_and_equality
#print axioms edge_and_equal

end LeanMathProofs.Range1401_1450.N1435
