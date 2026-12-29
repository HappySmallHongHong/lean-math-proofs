import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Aalen, A linear regression model for the analysis of life times
(1989), DOI10.1002/sim.4780080803. Binary covariate, one event time,
both risk sets nonempty. Least-squares hazard increments, expressed
using counts and the common linear-model design matrix. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1103
structure RiskSets where
  n₀ : ℝ
  n₁ : ℝ
  d₀ : ℝ
  d₁ : ℝ
  n0pos : 0<n₀
  n1pos : 0<n₁
  deaths0 : 0≤d₀ ∧ d₀≤n₀
  deaths1 : 0≤d₁ ∧ d₁≤n₁
def objective (R : RiskSets) (a b : ℝ) :=
  R.n₀*a^2-2*R.d₀*a+R.d₀+
  R.n₁*(a+b)^2-2*R.d₁*(a+b)+R.d₁
def baseline (R : RiskSets) := R.d₀/R.n₀
def increment (R : RiskSets) := R.d₁/R.n₁-baseline R
theorem decomposition (R : RiskSets) (a b : ℝ) :
    objective R a b =
    objective R (baseline R) (increment R)+
      R.n₀*(a-baseline R)^2+R.n₁*(a+b-R.d₁/R.n₁)^2 := by
  have hs : baseline R+increment R=R.d₁/R.n₁ := by unfold increment; ring
  have aux (n d z : ℝ) (hn:n≠0) :
      n*z^2-2*d*z+d=(n*(d/n)^2-2*d*(d/n)+d)+n*(z-d/n)^2 := by
    field_simp [hn]
    ring
  simp only [objective,hs]
  unfold baseline
  linarith only [aux R.n₀ R.d₀ a R.n0pos.ne',aux R.n₁ R.d₁ (a+b) R.n1pos.ne']
theorem minimizes (R : RiskSets) (a b : ℝ) :
    objective R (baseline R) (increment R)≤objective R a b := by
  rw [decomposition R a b]
  linarith [mul_nonneg R.n0pos.le (sq_nonneg (a-baseline R)),
    mul_nonneg R.n1pos.le (sq_nonneg (a+b-R.d₁/R.n₁))]
theorem cumulativeDifference (R S : RiskSets) :
    increment R+increment S=
      (R.d₁/R.n₁+S.d₁/S.n₁)-(R.d₀/R.n₀+S.d₀/S.n₀) := by unfold increment baseline; ring
def model : RiskSets := ⟨4,5,1,2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem concrete : baseline model=1/4 ∧ increment model=3/20 := by norm_num [baseline,increment,model]
#print axioms decomposition
#print axioms minimizes
#print axioms cumulativeDifference
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1103
