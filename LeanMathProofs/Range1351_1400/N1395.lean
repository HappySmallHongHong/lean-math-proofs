import Mathlib.Tactic
/-! Schnabel (1938) multiple-census abundance estimator, unadjusted
sum(C_i M_i)/sum R_i. Here two census product totals x,y and
positive recapture counts r,s. Deterministic aggregation only. -/
namespace LeanMathProofs.Range1351_1400.N1395
noncomputable def pooled (x y r s : ℝ) := (x+y)/(r+s)

theorem weighted_mean {x y r s : ℝ} (hr : 0<r) (hs : 0<s) :
    pooled x y r s = r/(r+s)*(x/r)+s/(r+s)*(y/s) := by
  have hp : 0<r+s := by positivity
  unfold pooled
  field_simp
  ring

theorem between_individual {x y r s : ℝ} (hr : 0<r) (hs : 0<s)
    (h : x/r≤y/s) : x/r≤pooled x y r s ∧ pooled x y r s≤y/s := by
  have hp : 0<r+s := by positivity
  have hc := (div_le_div_iff₀ hr hs).mp h
  unfold pooled
  constructor
  · exact (div_le_div_iff₀ hr hp).2 (by nlinarith)
  · exact (div_le_div_iff₀ hp hs).2 (by nlinarith)

theorem zero_recapture_increase {x y r : ℝ} (hy : 0<y) (hr : 0<r) :
    x/r<pooled x y r 0 := by
  unfold pooled
  rw [add_zero]
  exact (div_lt_div_iff_of_pos_right hr).2 (by linarith)

theorem witness : pooled 40 60 2 3=20 ∧ pooled 60 40 1 3=25 := by norm_num [pooled]
#print axioms weighted_mean
#print axioms between_individual
#print axioms zero_recapture_increase
#print axioms witness
end LeanMathProofs.Range1351_1400.N1395
