import Mathlib.Tactic
/-! DerSimonian–Laird, Meta-analysis in clinical trials (1986),
doi:10.1016/0197-2456(86)90046-2. Method-of-moments τ² estimator
max(0,(Q-(k-1))/C). Two-study version with positive inverse-variance
weights, fixed-effect mean, Cochran statistic, and C denominator. -/
namespace LeanMathProofs.Range1201_1250.N1248
noncomputable def avg (w z x y : ℝ) := (w*x+z*y)/(w+z)
noncomputable def Q (w z x y : ℝ) := w*(x-avg w z x y)^2+z*(y-avg w z x y)^2
noncomputable def C (w z : ℝ) := w+z-(w^2+z^2)/(w+z)
noncomputable def estimate (w z x y : ℝ) := max 0 ((Q w z x y-1)/C w z)

theorem Q_formula {w z : ℝ} (hw : 0<w) (hz : 0<z) (x y : ℝ) :
    Q w z x y = w*z/(w+z)*(x-y)^2 := by
  unfold Q avg
  have h : w+z ≠ 0 := by positivity
  field_simp
  ring

theorem C_formula {w z : ℝ} (hw : 0<w) (hz : 0<z) :
    C w z=2*w*z/(w+z) := by
  unfold C
  have h : w+z ≠ 0 := by positivity
  field_simp
  ring

theorem estimate_formula {w z : ℝ} (hw : 0<w) (hz : 0<z) (x y : ℝ) :
    estimate w z x y = max 0 (((x-y)^2-(1/w+1/z))/2) := by
  unfold estimate
  rw [Q_formula hw hz, C_formula hw hz]
  have h : w+z ≠ 0 := by positivity
  congr 1
  field_simp
  ring

theorem nontrivial_model : estimate 2 2 0 2=(3/2 : ℝ) ∧ estimate 2 2 0 0=0 := by
  norm_num [estimate,Q,C,avg]
#print axioms Q_formula
#print axioms C_formula
#print axioms estimate_formula
#print axioms nontrivial_model
end LeanMathProofs.Range1201_1250.N1248
