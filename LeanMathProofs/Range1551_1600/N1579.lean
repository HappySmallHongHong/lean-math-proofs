import Mathlib
namespace LeanMathProofs.Range1551_1600.N1579
noncomputable def cdf (a b x : ℝ) := 1-(1-x^a)^b
noncomputable def quantile (a b p : ℝ) := (1-(1-p)^(1/b))^(1/a)
theorem quantileInterior (a b p : ℝ) (ha : 0<a) (hb : 0<b) (hp : 0<p) (hp' : p<1) :
    0<quantile a b p ∧ quantile a b p<1 := by
  have hbase : 0<1-p := by linarith
  have hh : (1-p)^(1/b) < 1 := Real.rpow_lt_one hbase.le (by linarith) (by positivity)
  have hh' := Real.rpow_pos_of_pos hbase (1/b)
  have h : 0<1-(1-p)^(1/b) := by linarith
  exact ⟨Real.rpow_pos_of_pos h _, Real.rpow_lt_one h.le (by linarith) (by positivity)⟩
theorem quantileRightInverse (a b p : ℝ) (ha : 0<a) (hb : 0<b) (hp : 0<p) (hp' : p<1) :
    cdf a b (quantile a b p)=p := by
  have hbase : 0<1-p := by linarith
  have hh : (1-p)^(1/b) < 1 := Real.rpow_lt_one hbase.le (by linarith) (by positivity)
  have h : 0≤1-(1-p)^(1/b) := by linarith
  unfold cdf quantile
  rw [← Real.rpow_mul h, one_div_mul_cancel ha.ne', Real.rpow_one]
  rw [show 1-(1-(1-p)^(1/b))=(1-p)^(1/b) by ring]
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hb.ne', Real.rpow_one]
  ring
#print axioms quantileInterior
#print axioms quantileRightInverse
end LeanMathProofs.Range1551_1600.N1579
