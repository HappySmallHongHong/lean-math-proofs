import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Good (1953), The Population Frequencies of Species and the Estimation
of Population Parameters, DOI10.1093/biomet/40.3-4.237. The missing mass
estimator is the singleton fraction. Exact two-species iid sampling,
arbitrary natural sample size n+1, closed-form binomial mass. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1126
structure Population where
  p : ℝ
  p0 : 0<p
  p1 : p<1
def missing (P : Population) (n : ℕ) :=
  P.p*(1-P.p)^n+(1-P.p)*P.p^n
def expectedSingletons (P : Population) (n : ℕ) :=
  (n+1:ℝ)*P.p*(1-P.p)^n+(n+1:ℝ)*(1-P.p)*P.p^n
def estimateMean (P : Population) (n : ℕ) :=
  expectedSingletons P n/(n+1:ℝ)
theorem leaveOneOut (P : Population) (n : ℕ) : estimateMean P n=missing P n := by
  have hn : (n+1:ℝ)≠0 := by positivity
  unfold estimateMean expectedSingletons missing
  apply (div_eq_iff hn).2
  ring
theorem positiveBias (P : Population) (n : ℕ) :
    missing P (n+1)<estimateMean P n := by
  rw [leaveOneOut]
  unfold missing
  rw [pow_succ,pow_succ]
  have ha : 0<P.p^2*(1-P.p)^n := mul_pos (sq_pos_of_pos P.p0) (pow_pos (sub_pos.mpr P.p1) _)
  have hb : 0<(1-P.p)^2*P.p^n := mul_pos (sq_pos_of_pos (sub_pos.mpr P.p1)) (pow_pos P.p0 _)
  nlinarith
def model : Population := ⟨1/2,by norm_num,by norm_num⟩
theorem concrete : estimateMean model 1=1/2 ∧ missing model 2=1/4 := by
  norm_num [estimateMean,expectedSingletons,missing,model]
#print axioms leaveOneOut
#print axioms positiveBias
#print axioms model
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1126
