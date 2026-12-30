import Mathlib
namespace LeanMathProofs.Range1701_1750.N1705
/- Tweedie unit deviance on strictly positive values and interior power,
Zhu and Wang (2026), Eq (11). Homogeneity, exact normalization, and
the p=3/2 square-root expression, not an empirical prediction model. -/
noncomputable def dev (p y m : ℝ) : ℝ :=
  2*(y^(2-p)/((1-p)*(2-p))-y*m^(1-p)/(1-p)+m^(2-p)/(2-p))

theorem power_step (p c : ℝ) (hc : 0 < c) : c*c^(1-p)=c^(2-p) := by
  calc
    c*c^(1-p)=c^(1:ℝ)*c^(1-p) := by rw [Real.rpow_one]
    _=c^(1+(1-p)) := (Real.rpow_add hc 1 (1-p)).symm
    _=c^(2-p) := by congr 1; ring

theorem homogeneity (p c y m : ℝ) (hc : 0 < c) (hy : 0 < y) (hm : 0 < m) :
    dev p (c*y) (c*m)=c^(2-p)*dev p y m := by
  unfold dev
  rw [Real.mul_rpow hc.le hy.le,Real.mul_rpow hc.le hm.le,Real.mul_rpow hc.le hm.le]
  have h : c*y*(c^(1-p)*m^(1-p))=c^(2-p)*(y*m^(1-p)) := by
    calc
      c*y*(c^(1-p)*m^(1-p))=(c*c^(1-p))*(y*m^(1-p)) := by ring
      _=_ := by rw [power_step p c hc]
  rw [h]
  ring

theorem normalization (p y m : ℝ) (hy : 0 < y) (hm : 0 < m) :
    dev p y m=m^(2-p)*dev p (y/m) 1 := by
  have h := homogeneity p m (y/m) 1 hm (div_pos hy hm) (by norm_num)
  rw [show m*(y/m)=y by field_simp,mul_one] at h
  exact h

theorem perfect (p m : ℝ) (hp : 1 < p) (hp' : p < 2) (hm : 0 < m) :
    dev p m m=0 := by
  unfold dev
  rw [power_step p m hm]
  field_simp [show 1-p≠0 by linarith,show 2-p≠0 by linarith]
  ring

theorem three_halves (y m : ℝ) (hy : 0 < y) (hm : 0 < m) :
    dev (3/2) y m=4*(Real.sqrt y-Real.sqrt m)^2/Real.sqrt m := by
  have hs : 0<Real.sqrt m := Real.sqrt_pos.2 hm
  have hy2 := Real.sq_sqrt hy.le
  have hm2 := Real.sq_sqrt hm.le
  unfold dev
  rw [show 2-(3/2:ℝ)=1/2 by norm_num,show 1-(3/2:ℝ)=-(1/2) by norm_num,
      Real.rpow_neg hm.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt hs]
  nlinarith

theorem three_halves_zero (y m : ℝ) (hy : 0 < y) (hm : 0 < m) :
    0≤dev (3/2) y m ∧ (dev (3/2) y m=0 ↔ y=m) := by
  rw [three_halves y m hy hm]
  have h : 0<Real.sqrt m := Real.sqrt_pos.2 hm
  refine ⟨by positivity,?_⟩
  rw [div_eq_zero_iff,or_iff_left (ne_of_gt h),mul_eq_zero,or_iff_right (by norm_num : (4:ℝ)≠0),
      pow_eq_zero_iff (by norm_num : 2≠0),sub_eq_zero]
  exact Real.sqrt_inj hy.le hm.le

theorem nonzero_witness : dev (3/2) 4 1=4 := by
  rw [three_halves 4 1 (by norm_num) (by norm_num)]
  norm_num

#print axioms nonzero_witness
#print axioms power_step
#print axioms homogeneity
#print axioms normalization
#print axioms perfect
#print axioms three_halves
#print axioms three_halves_zero
end LeanMathProofs.Range1701_1750.N1705
