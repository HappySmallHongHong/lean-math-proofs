import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Kendall and Babington Smith (1939), The Problem of m Rankings,
DOI10.1214/aoms/1177732186; two judges, three untied ranked alternatives.
Centered ranks −1,0,1. W and Spearman's rho relation on this scope. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1140
structure CenteredRank where
  a : ℝ
  b : ℝ
  c : ℝ
  total : a+b+c=0
  norm : a^2+b^2+c^2=2
  ranks : (a=-1 ∨ a=0 ∨ a=1) ∧ (b=-1 ∨ b=0 ∨ b=1) ∧ (c=-1 ∨ c=0 ∨ c=1)
def concordance (R S : CenteredRank) :=
  ((R.a+S.a)^2+(R.b+S.b)^2+(R.c+S.c)^2)/8
def rho (R S : CenteredRank) :=
  (R.a*S.a+R.b*S.b+R.c*S.c)/2
theorem representation (R S : CenteredRank) :
    concordance R S=(1+rho R S)/2 := by
  unfold concordance rho
  nlinarith [R.norm,S.norm]
theorem bounds (R S : CenteredRank) : 0≤concordance R S ∧ concordance R S≤1 := by
  unfold concordance
  constructor
  · positivity
  · nlinarith [R.norm,S.norm,sq_nonneg (R.a-S.a),sq_nonneg (R.b-S.b),sq_nonneg (R.c-S.c)]
theorem exactAgreement (R S : CenteredRank) : concordance R S=1 ↔ R.a=S.a ∧ R.b=S.b ∧ R.c=S.c := by
  unfold concordance
  constructor
  · intro h
    have hsum : (R.a-S.a)^2+(R.b-S.b)^2+(R.c-S.c)^2=0 := by nlinarith [R.norm,S.norm]
    have ha : (R.a-S.a)^2=0 := by nlinarith [sq_nonneg (R.a-S.a),sq_nonneg (R.b-S.b),sq_nonneg (R.c-S.c)]
    have hb : (R.b-S.b)^2=0 := by nlinarith [sq_nonneg (R.a-S.a),sq_nonneg (R.b-S.b),sq_nonneg (R.c-S.c)]
    have hc : (R.c-S.c)^2=0 := by nlinarith [sq_nonneg (R.a-S.a),sq_nonneg (R.b-S.b),sq_nonneg (R.c-S.c)]
    constructor
    · nlinarith
    · constructor <;> nlinarith
  · rintro ⟨ha,hb,hc⟩
    rw [ha,hb,hc]
    nlinarith [S.norm]
def first : CenteredRank := ⟨-1,0,1,by norm_num,by norm_num,by norm_num⟩
def second : CenteredRank := ⟨0,-1,1,by norm_num,by norm_num,by norm_num⟩
theorem concrete : concordance first second=3/4 := by norm_num [concordance,first,second]
#print axioms representation
#print axioms bounds
#print axioms exactAgreement
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1140
