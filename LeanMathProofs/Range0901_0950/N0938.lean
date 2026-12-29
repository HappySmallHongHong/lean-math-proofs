import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Chew–MacCrimmon weighted utility (1979), Chew (1983): weighted utility
of a lottery is ratio of expected weighted utility and expected weight,
positive consequence-dependent weights. See Chew–Epstein, A unifying
approach to axiomatic non-expected utility theories, JET (1989),
DOI10.1016/0022-0531(89)90079-3, and explicit representation in
https://plato.stanford.edu/entries/decision-theory-descriptive/ equation2.
Three consequence lottery simplex; numeric representation of weighted
utility class. We prove strict betweenness and a concrete violation of
ordinary mixture independence. Not the complete axiomatic characterization
of preference relations. -/
namespace LeanMathProofs.Range0901_0950.N0938
structure Lottery where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0≤a
  hb : 0≤b
  hc : 0≤c
  sum : a+b+c=1

def mix (x y : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1) : Lottery where
  a := t*x.a+(1-t)*y.a
  b := t*x.b+(1-t)*y.b
  c := t*x.c+(1-t)*y.c
  ha := add_nonneg (mul_nonneg ht x.ha) (mul_nonneg (sub_nonneg.mpr ht') y.ha)
  hb := add_nonneg (mul_nonneg ht x.hb) (mul_nonneg (sub_nonneg.mpr ht') y.hb)
  hc := add_nonneg (mul_nonneg ht x.hc) (mul_nonneg (sub_nonneg.mpr ht') y.hc)
  sum := by nlinarith [congrArg (t*·) x.sum,congrArg ((1-t)*·) y.sum]

structure Utility where
  wa : ℝ
  wb : ℝ
  wc : ℝ
  wapos : 0<wa
  wbpos : 0<wb
  wcpos : 0<wc
  ua : ℝ
  ub : ℝ
  uc : ℝ

def den (U : Utility) (x : Lottery) := U.wa*x.a+U.wb*x.b+U.wc*x.c
def num (U : Utility) (x : Lottery) := U.ua*U.wa*x.a+U.ub*U.wb*x.b+U.uc*U.wc*x.c
noncomputable def score (U : Utility) (x : Lottery) := num U x/den U x

theorem denPositive (U : Utility) (x : Lottery) : 0<den U x := by
  have h1 := mul_nonneg U.wapos.le x.ha
  have h2 := mul_nonneg U.wbpos.le x.hb
  have h3 := mul_nonneg U.wcpos.le x.hc
  by_contra! h
  unfold den at h
  have ha : U.wa*x.a=0 := by linarith
  have hb : U.wb*x.b=0 := by linarith
  have hc : U.wc*x.c=0 := by linarith
  have ha' := (mul_eq_zero.mp ha).resolve_left U.wapos.ne'
  have hb' := (mul_eq_zero.mp hb).resolve_left U.wbpos.ne'
  have hc' := (mul_eq_zero.mp hc).resolve_left U.wcpos.ne'
  linarith [x.sum]

theorem denAffine (U : Utility) (x y : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    den U (mix x y t ht ht')=t*den U x+(1-t)*den U y := by simp only [den,mix]; ring
theorem numAffine (U : Utility) (x y : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    num U (mix x y t ht ht')=t*num U x+(1-t)*num U y := by simp only [num,mix]; ring

theorem between (U : Utility) (x y : Lottery) (t : ℝ) (ht : 0<t) (ht' : t<1)
    (h : score U x<score U y) :
    score U x<score U (mix x y t ht.le ht'.le) ∧
    score U (mix x y t ht.le ht'.le)<score U y := by
  have hx := denPositive U x
  have hy := denPositive U y
  have hm := denPositive U (mix x y t ht.le ht'.le)
  unfold score at h ⊢
  have hh := (div_lt_div_iff₀ hx hy).mp h
  constructor
  · apply (div_lt_div_iff₀ hx hm).2
    rw [denAffine,numAffine]
    nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hh)]
  · apply (div_lt_div_iff₀ hm hy).2
    rw [denAffine,numAffine]
    nlinarith [mul_pos ht (sub_pos.mpr hh)]

theorem indifferentMix (U : Utility) (x y : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1)
    (h : score U x=score U y) : score U (mix x y t ht ht')=score U x := by
  have hx := denPositive U x
  have hy := denPositive U y
  have hm := denPositive U (mix x y t ht ht')
  unfold score at h ⊢
  have hh := (div_eq_div_iff hx.ne' hy.ne').mp h
  apply (div_eq_div_iff hm.ne' hx.ne').2
  rw [denAffine,numAffine]
  nlinarith [congrArg ((1-t)*·) hh]

noncomputable def model : Utility := ⟨1,1,2,by norm_num,by norm_num,by norm_num,0,1,1/2⟩
noncomputable def x : Lottery := ⟨1/2,1/2,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def y : Lottery := ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def z : Lottery := ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem independenceFails : score model x=score model y ∧
    score model (mix x z (1/2) (by norm_num) (by norm_num)) <
      score model (mix y z (1/2) (by norm_num) (by norm_num)) := by
  norm_num [score,num,den,model,x,y,z,mix]

#print axioms denPositive
#print axioms denAffine
#print axioms numAffine
#print axioms between
#print axioms indifferentMix
#print axioms model
#print axioms independenceFails
end LeanMathProofs.Range0901_0950.N0938
