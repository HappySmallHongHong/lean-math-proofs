import Mathlib

/- CMS CLMC2026 B5. Symmetric quartic minimum −16, attained at √5.
   Real domain; explicit lower bound and witness. -/

namespace LeanMathProofs.Range1601_1650.N1646
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def f (x : ℝ) := (x^2+4*x+3)*(x^2-4*x+3)
theorem lower (x : ℝ) : -16 ≤ f x := by unfold f; nlinarith [sq_nonneg (x^2-5)]
theorem attained : f (Real.sqrt 5) = -16 := by
  unfold f
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  nlinarith

#print axioms lower
#print axioms attained
end LeanMathProofs.Range1601_1650.N1646
