import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Deming, Statistical Adjustment of Data (1943), errors in both
variables with known positive error-variance ratio. Profile the latent
point on a candidate affine line, weighted squared residual objective. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1119
structure Observation where
  x : ℝ
  y : ℝ
  lambda : ℝ
  positive : 0<lambda
def objective (O : Observation) (a b z : ℝ) :=
  (O.x-z)^2+(O.y-a-b*z)^2/O.lambda
def latent (O : Observation) (a b : ℝ) :=
  (O.lambda*O.x+b*(O.y-a))/(O.lambda+b^2)
def profile (O : Observation) (a b : ℝ) :=
  (O.y-a-b*O.x)^2/(O.lambda+b^2)
theorem decomposition (O : Observation) (a b z : ℝ) :
    objective O a b z =
      profile O a b+(O.lambda+b^2)/O.lambda*(z-latent O a b)^2 := by
  have h : O.lambda+b^2≠0 := (add_pos_of_pos_of_nonneg O.positive (sq_nonneg b)).ne'
  unfold objective profile latent
  field_simp [O.positive.ne',h]
  ring
theorem minimizes (O : Observation) (a b z : ℝ) :
    profile O a b ≤ objective O a b z := by
  rw [decomposition]
  have h : 0≤(O.lambda+b^2)/O.lambda := div_nonneg (add_nonneg O.positive.le (sq_nonneg b)) O.positive.le
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))
theorem attained (O : Observation) (a b : ℝ) :
    objective O a b (latent O a b)=profile O a b := by rw [decomposition]; simp
def model : Observation := ⟨0,2,1,by norm_num⟩
theorem concrete : latent model 0 1=1 ∧ profile model 0 1=2 := by
  norm_num [latent,profile,model]
#print axioms decomposition
#print axioms minimizes
#print axioms attained
#print axioms model
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1119
