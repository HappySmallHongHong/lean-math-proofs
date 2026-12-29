import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Miettinen (1974), Proportion of Disease Caused or Prevented by a Given
Exposure, Trait or Intervention, DOI10.1093/oxfordjournals.aje.a121617.
https://jhanley.biostat.mcgill.ca/c609/material/Miettinen1974.pdf
Two strata, standardized risk among exposed persons under nonexposure
assumed equal to the measured unexposed risk within each stratum.
The model is mathematical expected counts, not empirical causal inference. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1145
structure Stratum where
  exposed : ℝ
  unexposed : ℝ
  re : ℝ
  ru : ℝ
  ePos : 0<exposed
  uPos : 0<unexposed
  reRange : 0<re ∧ re≤1
  ruRange : 0<ru ∧ ru≤1
def observedExposed (S T : Stratum) := S.exposed*S.re+T.exposed*T.re
def observedUnexposed (S T : Stratum) := S.unexposed*S.ru+T.unexposed*T.ru
def expectedExposed (S T : Stratum) := S.exposed*S.ru+T.exposed*T.ru
def total (S T : Stratum) := observedExposed S T+observedUnexposed S T
def excess (S T : Stratum) := (observedExposed S T-expectedExposed S T)/total S T
def caseFraction (S T : Stratum) := observedExposed S T/total S T
def smr (S T : Stratum) := observedExposed S T/expectedExposed S T
theorem obsPos (S T : Stratum) : 0<observedExposed S T := add_pos (mul_pos S.ePos S.reRange.1) (mul_pos T.ePos T.reRange.1)
theorem expPos (S T : Stratum) : 0<expectedExposed S T := add_pos (mul_pos S.ePos S.ruRange.1) (mul_pos T.ePos T.ruRange.1)
theorem totalPos (S T : Stratum) : 0<total S T :=
  add_pos (obsPos S T) (add_pos (mul_pos S.uPos S.ruRange.1) (mul_pos T.uPos T.ruRange.1))
theorem standardizedIdentity (S T : Stratum) :
    excess S T=caseFraction S T*(1-1/smr S T) := by
  unfold excess caseFraction smr
  field_simp [(obsPos S T).ne',(expPos S T).ne',(totalPos S T).ne']
  ring
theorem stratumCaseWeights (S T : Stratum) :
    excess S T =
      (S.exposed*S.re/total S T)*(1-S.ru/S.re)+
      (T.exposed*T.re/total S T)*(1-T.ru/T.re) := by
  unfold excess observedExposed expectedExposed
  field_simp [(totalPos S T).ne',S.reRange.1.ne',T.reRange.1.ne']
  ring
def crudeRiskDifference (S T : Stratum) :=
  observedExposed S T/(S.exposed+T.exposed)-
  observedUnexposed S T/(S.unexposed+T.unexposed)
def low : Stratum := ⟨90,10,1/5,1/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
def high : Stratum := ⟨10,90,4/5,7/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem confoundingModel : low.ru<low.re ∧ high.ru<high.re ∧
    excess low high=1/9 ∧ crudeRiskDifference low high<0 := by
  norm_num [excess,total,observedExposed,observedUnexposed,expectedExposed,
    crudeRiskDifference,low,high]
#print axioms standardizedIdentity
#print axioms stratumCaseWeights
#print axioms confoundingModel
#print axioms low
#print axioms high
end LeanMathProofs.Range1101_1150.N1145
