import Mathlib
namespace LeanMathProofs.Range1551_1600.N1574
noncomputable def weight (α p : ℝ) := Real.exp (-((-Real.log p)^α))
theorem commonFixedPoint (α : ℝ) :
    weight α (Real.exp (-1)) = Real.exp (-1) := by
  simp [weight, Real.log_exp]
theorem interior (α p : ℝ) (hp : 0<p) (hp' : p<1) :
    0<weight α p ∧ weight α p<1 := by
  have hn : 0< -Real.log p := neg_pos.mpr (Real.log_neg hp hp')
  constructor
  · exact Real.exp_pos _
  · unfold weight
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos hn _)
theorem compoundInvariance (α p r : ℝ) (hp : 0<p) (hp' : p<1) (hr : 0<r) :
    weight α (p^r) = (weight α p)^(r^α) := by
  have hn : 0≤ -Real.log p := (neg_pos.mpr (Real.log_neg hp hp')).le
  unfold weight
  rw [Real.log_rpow hp, ← Real.exp_mul]
  congr 1
  rw [show -(r * Real.log p) = (-Real.log p)*r by ring, Real.mul_rpow hn hr.le]
  ring
#print axioms commonFixedPoint
#print axioms interior
#print axioms compoundInvariance
end LeanMathProofs.Range1551_1600.N1574
