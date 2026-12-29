import Mathlib.Tactic
/-! Somers (1962), A New Asymmetric Measure of Association for Ordinal
Variables, doi:10.2307/2090408. Exact 2×2 ordered contingency table
with counts a,b in first row and c,d in second row. The independent
variable determines the denominator of unequal pairs. -/
namespace LeanMathProofs.Range1251_1300.N1273
noncomputable def rowD (a b c d : ℝ) := (a*d-b*c)/((a+b)*(c+d))
noncomputable def colD (a b c d : ℝ) := (a*d-b*c)/((a+c)*(b+d))

theorem row_range {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0≤d) (hp : 0<(a+b)*(c+d)) :
    -1≤rowD a b c d ∧ rowD a b c d≤1 := by
  unfold rowD
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg ha hc,mul_nonneg hb hd,mul_nonneg ha hd]
  · apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg ha hc,mul_nonneg hb hd,mul_nonneg hb hc]

theorem reverse_rows (a b c d : ℝ) :
    rowD c d a b=-(rowD a b c d) := by
  unfold rowD
  rw [show c*b-d*a=-(a*d-b*c) by ring, mul_comm (c+d), neg_div]

theorem nontrivial_asymmetry :
    rowD 1 1 0 2=(1/2 : ℝ) ∧ colD 1 1 0 2=(2/3 : ℝ) := by
  norm_num [rowD,colD]
#print axioms row_range
#print axioms reverse_rows
#print axioms nontrivial_asymmetry
end LeanMathProofs.Range1251_1300.N1273
