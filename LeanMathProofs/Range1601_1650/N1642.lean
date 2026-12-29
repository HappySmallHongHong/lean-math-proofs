import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1642

-- Two-row stationary AR(1) covariance with innovation variance v.
def scale (r : ℝ) := Real.sqrt (1-r^2)
def marginal (r v : ℝ) := v/(1-r^2)
-- W = [[scale r,0],[-r,1]], covariance = marginal * [[1,r],[r,1]].
theorem two_row_whitening (r v : ℝ) (hr : r^2<1) :
    (scale r)^2*marginal r v=v ∧
    scale r*((-r)*marginal r v+r*marginal r v)=0 ∧
    (r^2-2*r*r+1)*marginal r v=v := by
  have hp : 0<1-r^2 := sub_pos.2 hr
  unfold scale marginal
  rw [Real.sq_sqrt (le_of_lt hp)]
  constructor
  · field_simp [ne_of_gt hp]
  constructor
  · ring
  · field_simp [ne_of_gt hp]
    ring
#print axioms two_row_whitening
end LeanMathProofs.Range1601_1650.N1642
