import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Kakwani (1977), Measurement of Tax Progressivity: An International
Comparison, DOI10.2307/2231833. Two equal-weight income groups ranked by
pretax income; concentration coefficient of taxes minus income Gini.
No reranking of posttax incomes; positive total tax and net income. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1139
structure TaxSystem where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  x0 : 0<x
  ordered : x≤y
  a0 : 0≤a
  b0 : 0≤b
  taxPos : 0<a+b
  netLow : 0<x-a
  netOrder : x-a≤y-b
def coeff (x y : ℝ) := (y-x)/(2*(x+y))
def progressivity (T : TaxSystem) := coeff T.a T.b-coeff T.x T.y
def rate (T : TaxSystem) := (T.a+T.b)/(T.x+T.y)
theorem signCriterion (T : TaxSystem) :
    0≤progressivity T ↔ T.a*T.y≤T.b*T.x := by
  have hp:0<2*(T.x+T.y) := by linarith [T.x0,T.ordered]
  have ht:0<2*(T.a+T.b) := by linarith [T.taxPos]
  unfold progressivity coeff
  rw [sub_nonneg,div_le_div_iff₀ hp ht]
  constructor <;> intro h <;> nlinarith
theorem redistribution (T : TaxSystem) :
    coeff T.x T.y-coeff (T.x-T.a) (T.y-T.b)=
      rate T/(1-rate T)*progressivity T := by
  have h1:T.x+T.y≠0 := by linarith [T.x0,T.ordered]
  have h2:T.x-T.a+(T.y-T.b)≠0 := by linarith [T.netLow,T.netOrder]
  have h3:T.a+T.b≠0 := T.taxPos.ne'
  have hn:T.x+T.y-(T.a+T.b)≠0 := by
    intro h; apply h2; linarith
  have hr : rate T/(1-rate T)=(T.a+T.b)/(T.x+T.y-(T.a+T.b)) := by
    unfold rate
    have hs : 1-(T.a+T.b)/(T.x+T.y)=(T.x+T.y-(T.a+T.b))/(T.x+T.y) := by
      field_simp [h1]
    rw [hs]
    field_simp [h1,hn]
  rw [hr]
  unfold progressivity coeff
  field_simp [h1,h2,h3,hn]
  ring
def model : TaxSystem := ⟨1,3,1/10,9/10,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem concrete : progressivity model=3/20 ∧ rate model=1/4 := by
  norm_num [progressivity,rate,coeff,model]
#print axioms signCriterion
#print axioms redistribution
#print axioms model
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1139
