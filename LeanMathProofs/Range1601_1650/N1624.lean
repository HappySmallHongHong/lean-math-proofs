import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1624

def kulczynski (a b c : ℝ) := (a/(a+b)+a/(a+c))/2
def jaccard (a b c : ℝ) := a/(a+b+c)
theorem relative_bounds (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    jaccard a b c ≤ kulczynski a b c ∧ kulczynski a b c ≤ 1 := by
  have hp : 0 < a+b := by linarith
  have hq : 0 < a+c := by linarith
  have hr : 0 < a+b+c := by linarith
  have h1 : a/(a+b+c) ≤ a/(a+b) := by
    apply (div_le_div_iff₀ hr hp).2; nlinarith [mul_nonneg (le_of_lt ha) hc]
  have h2 : a/(a+b+c) ≤ a/(a+c) := by
    apply (div_le_div_iff₀ hr hq).2; nlinarith [mul_nonneg (le_of_lt ha) hb]
  have h3 : a/(a+b) ≤ 1 := by apply (div_le_iff₀ hp).2; linarith
  have h4 : a/(a+c) ≤ 1 := by apply (div_le_iff₀ hq).2; linarith
  unfold kulczynski jaccard
  constructor <;> linarith
theorem balance_gap (a b c : ℝ) (hp : 0 < a+b) (hq : 0 < a+c) :
    kulczynski a b c - 2*a/(2*a+b+c) =
      a*(b-c)^2/(2*(a+b)*(a+c)*(2*a+b+c)) := by
  have hr : 0 < 2*a+b+c := by linarith
  unfold kulczynski
  field_simp [ne_of_gt hp,ne_of_gt hq,ne_of_gt hr]
  ring
#print axioms relative_bounds
#print axioms balance_gap
end LeanMathProofs.Range1601_1650.N1624
