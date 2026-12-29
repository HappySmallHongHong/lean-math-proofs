import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1632

def discrimination (p1 p0 : ℝ) := p1-p0
-- w event share, p1,p0 group-average prediction; q average squared prediction.
-- Calibration of the mean and second-moment score identity are explicit hypotheses.
theorem covariance_identity (w p1 p0 : ℝ) :
    w*p1-w*(w*p1+(1-w)*p0)=w*(1-w)*discrimination p1 p0 := by
  unfold discrimination; ring
theorem brier_equivalence_under_score (w p1 p0 q : ℝ) (hw : 0 < w) (hw1 : w < 1)
    (hmean : w*p1+(1-w)*p0=w) (hscore : q=w*p1) :
    1-(w-2*w*p1+q)/(w*(1-w))=discrimination p1 p0 := by
  have hd : 0 < w*(1-w) := mul_pos hw (sub_pos.2 hw1)
  unfold discrimination
  rw [hscore]
  field_simp [ne_of_gt hw,ne_of_gt (sub_pos.2 hw1)]
  linear_combination w*hmean
#print axioms covariance_identity
#print axioms brier_equivalence_under_score
end LeanMathProofs.Range1601_1650.N1632
