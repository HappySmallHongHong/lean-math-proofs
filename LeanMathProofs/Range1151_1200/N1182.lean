import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ding & VanderWeele, "Sensitivity Analysis Without Assumptions",
Epidemiology 27 (2016), 368–377: joint sensitivity bounding factor
xy/(x+y−1), with x,y risk-ratio sensitivity parameters ≥1.
This file proves deterministic algebraic properties of that factor, not
the causal sensitivity identification theorem or any clinical conclusion. -/
namespace LeanMathProofs.Range1151_1200.N1182
noncomputable section
structure Parameters where
  x : ℝ
  y : ℝ
  hx : 1 ≤ x
  hy : 1 ≤ y

def bound (p : Parameters) := p.x*p.y/(p.x+p.y-1)

theorem factor_bounds (p : Parameters) :
    1 ≤ bound p ∧ bound p ≤ p.x ∧ bound p ≤ p.y := by
  have hd : 0 < p.x+p.y-1 := by linarith [p.hx,p.hy]
  unfold bound
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr p.hx) (sub_nonneg.mpr p.hy)]
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ p.x by linarith [p.hx]) (sub_nonneg.mpr p.hx)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ p.y by linarith [p.hy]) (sub_nonneg.mpr p.hy)]

theorem improves_min (p : Parameters) (hx : 1 < p.x) (hy : 1 < p.y) :
    bound p < min p.x p.y := by
  have hd : 0 < p.x+p.y-1 := by linarith
  unfold bound
  apply lt_min
  · apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos (show 0 < p.x by linarith) (sub_pos.mpr hx)]
  · apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos (show 0 < p.y by linarith) (sub_pos.mpr hy)]

def model : Parameters := ⟨2,3,by norm_num,by norm_num⟩
theorem model_bound : bound model = 3/2 := by norm_num [bound,model]

#print axioms factor_bounds
#print axioms improves_min
#print axioms model_bound
end
end LeanMathProofs.Range1151_1200.N1182
