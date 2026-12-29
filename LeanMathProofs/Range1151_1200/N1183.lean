import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Dorfman, Annals of Mathematical Statistics 14 (1943), 436–440,
p. 437: independent binary status with prevalence p; perfect group test
and individual retesting of every member of a positive pool.
Tests/person = 1/n + 1-(1-p)^n for pool size n≥2. The result compares
size-two and size-three pools, not a clinical protocol recommendation. -/
namespace LeanMathProofs.Range1151_1200.N1183
noncomputable section
structure Population where
  p : ℝ
  h0 : 0 ≤ p
  h1 : p ≤ 1

def testsPerPerson (s : Population) (n : ℕ) : ℝ := 1/(n : ℝ)+1-(1-s.p)^n

theorem pair_saves_iff (s : Population) :
    testsPerPerson s 2 < 1 ↔ 1/2 < (1-s.p)^2 := by
  unfold testsPerPerson
  norm_num
  constructor <;> intro h <;> linarith

theorem triple_vs_pair (s : Population) :
    testsPerPerson s 3 < testsPerPerson s 2 ↔ s.p*(1-s.p)^2 < 1/6 := by
  unfold testsPerPerson
  norm_num
  constructor <;> intro h <;> nlinarith

def model : Population := ⟨1/10,by norm_num,by norm_num⟩
theorem model_saves : testsPerPerson model 3 < testsPerPerson model 2 ∧ testsPerPerson model 2 < 1 := by
  norm_num [testsPerPerson,model]

#print axioms pair_saves_iff
#print axioms triple_vs_pair
#print axioms model_saves
end
end LeanMathProofs.Range1151_1200.N1183
