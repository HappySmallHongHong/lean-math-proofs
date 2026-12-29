import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Hosking (1990), JRSS B 52, 105–124, equations for L-moments as linear
combinations of expected order statistics. For iid Bernoulli variables,
probability of one in kth order statistic of r trials is the upper binomial
tail. Here r≤3; explicit formulas arise from disjoint count cases. -/
namespace LeanMathProofs.Range1151_1200.N1197
noncomputable section
structure Bernoulli where
  p : ℝ
  positive : 0 < p
  belowOne : p < 1

def orderMin2 (p : ℝ) := p^2
def orderMax2 (p : ℝ) := 1-(1-p)^2
def orderMin3 (p : ℝ) := p^3
def orderMedian3 (p : ℝ) := 3*p^2*(1-p)+p^3
def orderMax3 (p : ℝ) := 1-(1-p)^3
def L2 (p : ℝ) := (orderMax2 p-orderMin2 p)/2
def L3 (p : ℝ) := (orderMax3 p-2*orderMedian3 p+orderMin3 p)/3

theorem moment_formulas (p : ℝ) :
    L2 p = p*(1-p) ∧ L3 p = p*(1-p)*(1-2*p) := by
  constructor <;> simp only [L2,L3,orderMin2,orderMax2,orderMin3,orderMedian3,orderMax3] <;> ring

theorem skew_ratio (b : Bernoulli) :
    L3 b.p / L2 b.p = 1-2*b.p := by
  rw [(moment_formulas b.p).1, (moment_formulas b.p).2]
  have h : b.p*(1-b.p) ≠ 0 := mul_ne_zero (ne_of_gt b.positive)
    (ne_of_gt (sub_pos.mpr b.belowOne))
  exact (div_eq_iff h).mpr (by ring)

theorem strict_range (b : Bernoulli) : -1 < L3 b.p / L2 b.p ∧ L3 b.p / L2 b.p < 1 := by
  rw [skew_ratio]
  constructor <;> linarith [b.positive,b.belowOne]

def model : Bernoulli := ⟨1/4,by norm_num,by norm_num⟩
theorem model_skew : L3 model.p / L2 model.p = 1/2 := by rw [skew_ratio]; norm_num [model]

#print axioms moment_formulas
#print axioms skew_ratio
#print axioms strict_range
#print axioms model_skew
end
end LeanMathProofs.Range1151_1200.N1197
