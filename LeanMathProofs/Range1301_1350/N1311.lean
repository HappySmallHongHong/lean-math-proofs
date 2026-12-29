import Mathlib.Tactic
/-! Hall–Tideman (1967), Measures of Concentration, JASA 62.
Two ordered shares x and 1-x, x≥1/2. Rank-weighted
HTI=1/(2 Σ i*s_i-1). Compare with unnormalized HHI. -/
namespace LeanMathProofs.Range1301_1350.N1311
noncomputable def hti (x : ℝ) := 1/(3-2*x)
noncomputable def hhi (x : ℝ) := x^2+(1-x)^2

theorem comparison_gap {x : ℝ} (hx : x≤1) :
    hti x-hhi x=2*(1-x)^2*(2*x-1)/(3-2*x) := by
  have hp : 0<3-2*x := by linarith
  unfold hti hhi
  field_simp
  ring

theorem comparison {x : ℝ} (hx : 1/2≤x) (hx' : x≤1) :
    hhi x≤hti x := by
  have h := comparison_gap hx'
  have hp : 0<3-2*x := by linarith
  have hq : 0≤2*x-1 := by linarith
  have hn : 0≤2*(1-x)^2*(2*x-1)/(3-2*x) := by positivity
  linarith

theorem sharp_range {x : ℝ} (hx : 1/2≤x) (hx' : x≤1) :
    1/2≤hti x ∧ hti x≤1 := by
  have hp : 0<3-2*x := by linarith
  unfold hti
  constructor
  · apply (le_div_iff₀ hp).2; linarith
  · apply (div_le_iff₀ hp).2; linarith

theorem witness : hti (3/4)=2/3 ∧ hhi (3/4)=5/8 ∧
    hti (1/2)=1/2 ∧ hti 1=1 := by norm_num [hti,hhi]
#print axioms comparison_gap
#print axioms comparison
#print axioms sharp_range
#print axioms witness
end LeanMathProofs.Range1301_1350.N1311
