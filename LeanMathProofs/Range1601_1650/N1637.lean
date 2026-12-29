import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1637

-- Singh–Maddala positive coordinate t=(x/b)^a.
def cdfCoordinate (q t : ℝ) := 1-(1+t)^(-q)
def inverseCoordinate (q u : ℝ) := (1-u)^(-1/q)-1
theorem cdf_inverse_coordinate (q u : ℝ) (hq : q≠0) (hu : u < 1) :
    cdfCoordinate q (inverseCoordinate q u)=u := by
  unfold cdfCoordinate inverseCoordinate
  rw [show 1+((1-u)^(-1/q)-1)=(1-u)^(-1/q) by ring]
  rw [← Real.rpow_mul (by linarith : 0 ≤ 1-u)]
  rw [show (-1/q)*(-q)=1 by field_simp [hq], Real.rpow_one]
  ring
theorem inverse_cdf_coordinate (q t : ℝ) (hq : q≠0) (ht : 0 ≤ t) :
    inverseCoordinate q (cdfCoordinate q t)=t := by
  unfold inverseCoordinate cdfCoordinate
  rw [show 1-(1-(1+t)^(-q))=(1+t)^(-q) by ring]
  rw [← Real.rpow_mul (by linarith : 0 ≤ 1+t)]
  rw [show (-q)*(-1/q)=1 by field_simp [hq], Real.rpow_one]
  ring
theorem quantile_coordinate_nonneg (q u : ℝ) (hq : 0 < q) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ inverseCoordinate q u := by
  unfold inverseCoordinate
  have hp : 0 < 1-u := sub_pos.2 hu1
  have hl := Real.rpow_le_rpow_of_exponent_ge hp (by linarith : 1-u ≤ 1) (show -1/q ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hq))
  rw [Real.rpow_zero] at hl
  linarith
def fullCdf (a b q x : ℝ) := cdfCoordinate q ((x/b)^a)
def fullQuantile (a b q u : ℝ) := b*(inverseCoordinate q u)^(1/a)
theorem full_cdf_quantile (a b q u : ℝ) (ha : a≠0) (hb : b≠0) (hq : 0 < q)
    (hu0 : 0 ≤ u) (hu1 : u < 1) : fullCdf a b q (fullQuantile a b q u)=u := by
  have ht := quantile_coordinate_nonneg q u hq hu0 hu1
  unfold fullCdf fullQuantile
  rw [show b*(inverseCoordinate q u)^(1/a)/b=(inverseCoordinate q u)^(1/a) by field_simp [hb]]
  rw [← Real.rpow_mul ht,show 1/a*a=1 by field_simp [ha],Real.rpow_one]
  exact cdf_inverse_coordinate q u (ne_of_gt hq) hu1
#print axioms full_cdf_quantile
#print axioms cdf_inverse_coordinate
#print axioms inverse_cdf_coordinate
#print axioms quantile_coordinate_nonneg
end LeanMathProofs.Range1601_1650.N1637
