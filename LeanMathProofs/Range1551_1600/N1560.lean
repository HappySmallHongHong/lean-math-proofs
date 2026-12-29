import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1560

-- Albalahi, DML 18 (2026), Lemma 2.1, both branches of HSO edge function.
noncomputable def phi (x y : ℝ) := Real.sqrt (x^2+y^2)/min x y
theorem decreasingBranch (a b y : ℝ) (ha:0<a) (hab:a<b) (hby:b≤y) :
    phi b y < phi a y := by
  have hb := ha.trans hab
  have hy := hb.trans_le hby
  unfold phi
  rw [min_eq_left hby,min_eq_left (hab.le.trans hby)]
  apply (div_lt_div_iff₀ hb ha).mpr
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤b^2+y^2),Real.sq_sqrt (by positivity : 0≤a^2+y^2)]
  have hh : a^2<b^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hh (sq_pos_of_pos hy)]
theorem increasingBranch (a b y : ℝ) (hy:0<y) (hya:y≤a) (hab:a<b) :
    phi a y<phi b y := by
  unfold phi
  rw [min_eq_right hya,min_eq_right (hya.trans hab.le)]
  apply div_lt_div_of_pos_right _ hy
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

#print axioms decreasingBranch
#print axioms increasingBranch

end LeanMathProofs.Range1551_1600.N1560
