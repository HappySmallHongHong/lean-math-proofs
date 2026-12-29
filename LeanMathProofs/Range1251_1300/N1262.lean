import Mathlib.Tactic
/-! Rubin, Multiple Imputation, Survey Methodology (1986), p.44:
T_M = within variance + (1+1/M)B_M, B_M sample variance of
imputation estimates. Exact M=2 scalar formulas; input variances
are nonnegative. No confidence-coverage claim. -/
namespace LeanMathProofs.Range1251_1300.N1262
noncomputable def center (x y : ℝ) := (x+y)/2
noncomputable def between (x y : ℝ) := (x-center x y)^2+(y-center x y)^2
noncomputable def total (x y u v : ℝ) := (u+v)/2+(1+1/2)*between x y

theorem between_formula (x y : ℝ) : between x y=(x-y)^2/2 := by
  unfold between center; ring

theorem penalty_zero_iff (x y u v : ℝ) :
    total x y u v ≥ (u+v)/2 ∧
    (total x y u v=(u+v)/2 ↔ x=y) := by
  unfold total
  rw [between_formula]
  constructor
  · nlinarith [sq_nonneg (x-y)]
  · constructor
    · intro h; nlinarith [sq_nonneg (x-y)]
    · intro h; rw [h]; ring

theorem calibration_invariance (x y u v k c : ℝ) :
    total (k*x+c) (k*y+c) (k^2*u) (k^2*v)=k^2*total x y u v := by
  unfold total
  rw [between_formula,between_formula]
  ring

theorem nontrivial_model : total 1 3 2 4=6 := by
  norm_num [total,between,center]
#print axioms between_formula
#print axioms penalty_zero_iff
#print axioms calibration_invariance
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1262
