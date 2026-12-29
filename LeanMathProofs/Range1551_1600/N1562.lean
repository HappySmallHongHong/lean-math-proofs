import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1562

-- Smirnov, DML 18 (2026), defects for complementary Sombor edge (p.101).
noncomputable def defect (a b : ℝ) := Real.sqrt 2-Real.sqrt (a^2+b^2)/(max a b)
theorem increasing_defect_for_fixed_endpoint (a b c : ℝ) (ha:0<a) (hab:a≤b) (hbc:b<c) :
    defect a b < defect a c := by
  unfold defect
  rw [max_eq_right hab,max_eq_right (hab.trans hbc.le)]
  have hb : 0<b := ha.trans_le hab
  have hc : 0<c := hb.trans hbc
  have hs1 := Real.sq_sqrt (by positivity : 0≤a^2+b^2)
  have hs2 := Real.sq_sqrt (by positivity : 0≤a^2+c^2)
  have hp1 := Real.sqrt_nonneg (a^2+b^2)
  have hp2 := Real.sqrt_nonneg (a^2+c^2)
  suffices hx : Real.sqrt (a^2+c^2)/c < Real.sqrt (a^2+b^2)/b by linarith
  apply (div_lt_div_iff₀ hc hb).2
  apply (sq_lt_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,mul_pow,hs1,hs2]
  have hh : a^2*b^2 < a^2*c^2 := by
    apply mul_lt_mul_of_pos_left
    · nlinarith
    · positivity
  nlinarith

#print axioms increasing_defect_for_fixed_endpoint

end LeanMathProofs.Range1551_1600.N1562
