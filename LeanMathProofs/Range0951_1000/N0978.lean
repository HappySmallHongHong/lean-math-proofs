import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
/-! Amos Tversky, Features of Similarity, Psychological Review 84 (1977),
pp332,345–347: contrast representation and additive feature specialization.
https://worthylab.org/wp-content/uploads/2021/08/tversky1977_featuresofsimilarity_psychreview.pdf#page=19 .
Finite feature sets, nonnegative additive feature measure; numeric contrast
representation, not a derivation of the psychometric solvability axioms.
We derive exactly the asymmetry from unequal feature measures and exhibit
a non-symmetric model, plus equal-prominence reduction. -/
namespace LeanMathProofs.Range0951_1000.N0978
variable {F : Type*} [DecidableEq F]
structure Contrast (F : Type*) [DecidableEq F] where
  measure : Finset F → ℝ
  nonneg : ∀ a, 0≤measure a
  empty : measure ∅=0
  additive : ∀ a b, Disjoint a b → measure (a∪b)=measure a+measure b
  theta : ℝ
  alpha : ℝ
  beta : ℝ
  theta0 : 0≤theta
  alpha0 : 0≤alpha
  beta0 : 0≤beta

def score (C : Contrast F) (a b : Finset F) : ℝ :=
  C.theta*C.measure (a∩b)-C.alpha*C.measure (a\b)-C.beta*C.measure (b\a)

theorem splitMeasure (C : Contrast F) (a b : Finset F) :
    C.measure a=C.measure (a∩b)+C.measure (a\b) := by
  have hu : (a∩b)∪(a\b)=a := by ext x; simp; tauto
  have hd : Disjoint (a∩b) (a\b) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  rw [← C.additive _ _ hd,hu]

theorem scoreFormula (C : Contrast F) (a b : Finset F) :
    score C a b=(C.theta+C.alpha+C.beta)*C.measure (a∩b) -
      C.alpha*C.measure a - C.beta*C.measure b := by
  have h := splitMeasure C a b
  have h' := splitMeasure C b a
  rw [Finset.inter_comm b a] at h'
  unfold score
  rw [h,h']; ring

theorem asymmetry (C : Contrast F) (a b : Finset F) :
    score C a b-score C b a=(C.beta-C.alpha)*(C.measure a-C.measure b) := by
  rw [scoreFormula,scoreFormula,Finset.inter_comm b a]
  ring

theorem symmetricIff (C : Contrast F) (a b : Finset F) :
    score C a b=score C b a ↔ C.alpha=C.beta ∨ C.measure a=C.measure b := by
  have h := asymmetry C a b
  constructor
  · intro he
    have hz : (C.beta-C.alpha)*(C.measure a-C.measure b)=0 := by linarith
    rcases mul_eq_zero.mp hz with hh|hh
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (he|he)
    · rw [he,sub_self,zero_mul] at h; linarith
    · rw [he,sub_self,mul_zero] at h; linarith

theorem equalProminenceRank (C : Contrast F) (a b c d : Finset F)
    (hp : C.measure a=C.measure c) (hq : C.measure b=C.measure d)
    (hw : 0<C.theta+C.alpha+C.beta) :
    score C a b≤score C c d ↔ C.measure (a∩b)≤C.measure (c∩d) := by
  rw [scoreFormula,scoreFormula,hp,hq]
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) hw
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hw.le]

def cardinalModel : Contrast ℕ where
  measure a := a.card
  nonneg := by intro a; exact_mod_cast Nat.zero_le a.card
  empty := by norm_num
  additive := by intro a b h; exact_mod_cast Finset.card_union_of_disjoint h
  theta := 1
  alpha := 2
  beta := 1
  theta0 := by norm_num
  alpha0 := by norm_num
  beta0 := by norm_num

theorem concrete : score cardinalModel {0} {0,1}=0 ∧ score cardinalModel {0,1} {0}= -1 := by
  rw [scoreFormula,scoreFormula]; norm_num [cardinalModel,Finset.inter_comm]

#print axioms splitMeasure
#print axioms scoreFormula
#print axioms asymmetry
#print axioms symmetricIff
#print axioms equalProminenceRank
#print axioms cardinalModel
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0978
