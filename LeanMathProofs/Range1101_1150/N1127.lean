import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Gwet (2008), Computing inter-rater reliability and its variance in
the presence of high agreement, DOI10.1348/000711006X126600.
Binary rating, two raters, population contingency frequencies. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1127
structure Ratings where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  a0 : 0≤a
  b0 : 0≤b
  c0 : 0≤c
  d0 : 0≤d
  total : a+b+c+d=1
def prevalence (R : Ratings) := (2*R.a+R.b+R.c)/2
def agreement (R : Ratings) := R.a+R.d
def chance (R : Ratings) := 2*prevalence R*(1-prevalence R)
def ac1 (R : Ratings) := (agreement R-chance R)/(1-chance R)
def kappaChance (R : Ratings) :=
  (R.a+R.b)*(R.a+R.c)+(R.c+R.d)*(R.b+R.d)
def kappa (R : Ratings) := (agreement R-kappaChance R)/(1-kappaChance R)
theorem chanceBounds (R : Ratings) : 0≤chance R ∧ chance R≤1/2 := by
  have h0:0≤prevalence R := by unfold prevalence; linarith [R.a0,R.b0,R.c0]
  have h1:prevalence R≤1 := by unfold prevalence; linarith [R.total,R.b0,R.c0,R.d0]
  unfold chance
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
  · nlinarith [sq_nonneg (prevalence R-1/2)]
theorem highAgreement (R : Ratings) :
    2*agreement R-1≤ac1 R ∧ ac1 R≤agreement R := by
  have hc:=chanceBounds R
  have hd : 0<1-chance R := by linarith
  have ha : agreement R≤1 := by unfold agreement; linarith [R.total,R.b0,R.c0]
  unfold ac1
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc.2)]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hc.1]
def model : Ratings := ⟨0,1/20,1/20,9/10,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem prevalenceParadox : agreement model=9/10 ∧ kappa model<0 ∧ ac1 model>4/5 := by
  norm_num [agreement,kappa,kappaChance,ac1,chance,prevalence,model]
#print axioms chanceBounds
#print axioms highAgreement
#print axioms model
#print axioms prevalenceParadox
end LeanMathProofs.Range1101_1150.N1127
