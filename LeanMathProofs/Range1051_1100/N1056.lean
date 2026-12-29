import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
/-! Gneiting and Raftery (2007), Strictly Proper Scoring Rules,
https://sites.stat.washington.edu/people/raftery/Research/PDF/Gneiting2007jasa.pdf
§4.4, Eq(27): univariate Dawid–Sebastiani score (loss convention), expected under
true finite mean and positive variance. Moment-level representation. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1056
structure Moments where
  mean : ℝ
  var : ℝ
  positive : 0<var
def expected (truth report : Moments) :=
  Real.log report.var+(truth.var+(truth.mean-report.mean)^2)/report.var
theorem proper (T R : Moments) : expected T T≤expected T R := by
  have hp : 0<T.var/R.var := div_pos T.positive R.positive
  have hlog := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div T.positive.ne' R.positive.ne'] at hlog
  have hsq : 0≤(T.mean-R.mean)^2/R.var := div_nonneg (sq_nonneg _) R.positive.le
  unfold expected
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,div_self T.positive.ne']
  rw [add_div]
  linarith
theorem sameVarianceStrict (T R : Moments) (hv:T.var=R.var) (hm:T.mean≠R.mean) :
    expected T T<expected T R := by
  have hsq : 0<(T.mean-R.mean)^2/T.var := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hm)) T.positive
  unfold expected
  rw [←hv]
  rw [add_div (T.var) ((T.mean-R.mean)^2)]
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,div_self T.positive.ne']
  linarith
def truth : Moments := ⟨0,1,by norm_num⟩
def report : Moments := ⟨2,1,by norm_num⟩
theorem model : expected truth truth=1 ∧ expected truth report=5 := by
  norm_num [expected,truth,report,Real.log_one]
#print axioms proper
#print axioms sameVarianceStrict
#print axioms truth
#print axioms model
end LeanMathProofs.Range1051_1100.N1056
