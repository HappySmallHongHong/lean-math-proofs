import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1638

-- Dagum coordinate t=(x/b)^a; cdf = (t/(1+t))^p.
def cdfCoordinate (p t : ℝ) := (t/(1+t))^p
def inverseCoordinate (p u : ℝ) := u^(1/p)/(1-u^(1/p))
theorem cdf_inverse_coordinate (p u : ℝ) (hp : 0 < p) (hu : 0 < u) (hu1 : u < 1) :
    cdfCoordinate p (inverseCoordinate p u)=u := by
  have hv : u^(1/p)<1 := by
    have h := Real.rpow_lt_rpow (le_of_lt hu) hu1 (show 0 < 1/p by positivity)
    simpa using h
  have hd : 1-u^(1/p)≠0 := ne_of_gt (sub_pos.2 hv)
  unfold cdfCoordinate inverseCoordinate
  have he : (u^(1/p)/(1-u^(1/p)))/(1+u^(1/p)/(1-u^(1/p)))=u^(1/p) := by
    have hh : 1+u^(1/p)/(1-u^(1/p))≠0 := by
      intro h; have := (div_eq_iff hd).1 (show u^(1/p)/(1-u^(1/p))=-1 by linarith); nlinarith
    field_simp [hd,hh]
  rw [he,← Real.rpow_mul (le_of_lt hu),show 1/p*p=1 by field_simp [ne_of_gt hp],Real.rpow_one]
theorem inverse_cdf_coordinate (p t : ℝ) (hp : p≠0) (ht : 0 ≤ t) :
    inverseCoordinate p (cdfCoordinate p t)=t := by
  have hd : 0 < 1+t := by linarith
  have hq : 0 ≤ t/(1+t) := by positivity
  have hq1 : t/(1+t)<1 := (div_lt_iff₀ hd).2 (by linarith)
  unfold inverseCoordinate cdfCoordinate
  rw [← Real.rpow_mul hq,show p*(1/p)=1 by field_simp [hp],Real.rpow_one]
  field_simp [ne_of_gt hd,ne_of_gt (sub_pos.2 hq1)]
def fullCdf (a b p x : ℝ) := cdfCoordinate p ((x/b)^a)
def fullQuantile (a b p u : ℝ) := b*(inverseCoordinate p u)^(1/a)
theorem full_cdf_quantile (a b p u : ℝ) (ha : a≠0) (hb : b≠0) (hp : 0 < p)
    (hu0 : 0 < u) (hu1 : u < 1) : fullCdf a b p (fullQuantile a b p u)=u := by
  have hv : u^(1/p)<1 := by
    have h := Real.rpow_lt_rpow (le_of_lt hu0) hu1 (show 0 < 1/p by positivity)
    simpa using h
  have ht : 0 ≤ inverseCoordinate p u := div_nonneg (Real.rpow_nonneg (le_of_lt hu0) _) (sub_nonneg.2 (le_of_lt hv))
  unfold fullCdf fullQuantile
  rw [show b*(inverseCoordinate p u)^(1/a)/b=(inverseCoordinate p u)^(1/a) by field_simp [hb]]
  rw [← Real.rpow_mul ht,show 1/a*a=1 by field_simp [ha],Real.rpow_one]
  exact cdf_inverse_coordinate p u hp hu0 hu1
#print axioms full_cdf_quantile
#print axioms cdf_inverse_coordinate
#print axioms inverse_cdf_coordinate
end LeanMathProofs.Range1601_1650.N1638
