import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! An Entropy-Based Knowledge Measure for Atanassov's Intuitionistic
Fuzzy Sets, Entropy20(12)981 (2018), Definition5 KP1–KP4:
https://www.mdpi.com/1099-4300/20/12/981
Single-element universe specialization, also explicitly used in the
article's examples. Degree of knowledge increases with |u-v| and falls
with hesitancy 1-u-v; endpoints and complement symmetry as in the source.
We derive factorization through the two features and supply a distinct
simple valid model, not a replication of the source logarithmic formula.
-/
namespace LeanMathProofs.Range0851_0900.N0863
structure Grade where
  u : ℝ
  v : ℝ
  u0 : 0≤u
  v0 : 0≤v
  sumBound : u+v≤1

def delta (a : Grade) : ℝ := |a.u-a.v|
def hesitation (a : Grade) : ℝ := 1-a.u-a.v
def crisp (a : Grade) : Prop := (a.u=1 ∧ a.v=0) ∨ (a.u=0 ∧ a.v=1)
def complement (a : Grade) : Grade := ⟨a.v,a.u,a.v0,a.u0,by linarith [a.sumBound]⟩

structure Measure where
  score : Grade→ℝ
  range : ∀ a, 0≤score a ∧ score a≤1
  kp1 : ∀ a, score a=1 ↔ crisp a
  kp2 : ∀ a, score a=0 ↔ hesitation a=1
  kp3 : ∀ a b, delta a≤delta b → hesitation b≤hesitation a → score a≤score b
  kp4 : ∀ a, score (complement a)=score a

theorem featureBound (a : Grade) : 0≤delta a ∧ delta a≤a.u+a.v := by
  unfold delta
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [a.u0],by linarith [a.v0]⟩⟩

noncomputable def canonical (a : Grade) : Grade :=
  ⟨(a.u+a.v+delta a)/2,(a.u+a.v-delta a)/2,
    by linarith [a.u0,a.v0,(featureBound a).1],
    by linarith [(featureBound a).2],by linarith [a.sumBound]⟩

theorem canonicalFeatures (a : Grade) : delta (canonical a)=delta a ∧
    hesitation (canonical a)=hesitation a := by
  constructor
  · change |(a.u+a.v+delta a)/2-(a.u+a.v-delta a)/2|=delta a
    rw [show (a.u+a.v+delta a)/2-(a.u+a.v-delta a)/2=delta a by ring,
      abs_of_nonneg (featureBound a).1]
  · change 1-(a.u+a.v+delta a)/2-(a.u+a.v-delta a)/2=1-a.u-a.v
    ring

theorem determinedByFeatures (M : Measure) (a b : Grade) (hD : delta a=delta b)
    (hH : hesitation a=hesitation b) : M.score a=M.score b :=
  le_antisymm (M.kp3 a b hD.le hH.ge) (M.kp3 b a hD.ge hH.le)

theorem canonicalScore (M : Measure) (a : Grade) : M.score a=M.score (canonical a) :=
  determinedByFeatures M a _ (canonicalFeatures a).1.symm (canonicalFeatures a).2.symm

noncomputable def value (a : Grade) : ℝ := (delta a+1-hesitation a)/2

theorem valueMax (a : Grade) : value a=max a.u a.v := by
  unfold value delta hesitation
  rcases le_total a.u a.v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring

noncomputable def model : Measure where
  score := value
  range := by intro a; rw [valueMax]; exact ⟨le_trans a.u0 (le_max_left _ _),max_le (by linarith [a.sumBound,a.v0]) (by linarith [a.sumBound,a.u0])⟩
  kp1 := by
    intro a
    rw [valueMax]
    rcases le_total a.u a.v with h|h
    · rw [max_eq_right h]
      constructor
      · intro e; exact Or.inr ⟨by linarith [a.u0,a.sumBound],e⟩
      · rintro (⟨hu,hv⟩|⟨hu,hv⟩)
        · linarith
        · exact hv
    · rw [max_eq_left h]
      constructor
      · intro e; exact Or.inl ⟨e,by linarith [a.v0,a.sumBound]⟩
      · rintro (⟨hu,hv⟩|⟨hu,hv⟩)
        · exact hu
        · linarith
  kp2 := by
    intro a
    rw [valueMax]
    unfold hesitation
    constructor
    · intro e
      have hu : a.u≤0 := by rw [← e]; exact le_max_left _ _
      have hv : a.v≤0 := by rw [← e]; exact le_max_right _ _
      linarith [a.u0,a.v0]
    · intro e
      exact le_antisymm (max_le (by linarith [a.v0]) (by linarith [a.u0])) (le_trans a.u0 (le_max_left _ _))
  kp3 := by intro a b hD hH; unfold value; linarith
  kp4 := by intro a; rw [valueMax,valueMax]; exact max_comm _ _

theorem modelStrict (a b : Grade) (hD : delta a≤delta b) (hH : hesitation b≤hesitation a)
    (h : delta a<delta b ∨ hesitation b<hesitation a) : model.score a<model.score b := by
  change value a<value b
  unfold value
  rcases h with h|h <;> linarith

noncomputable def sample : Grade := ⟨2/5,1/5,by norm_num,by norm_num,by norm_num⟩
theorem concrete : model.score sample=2/5 := by
  change value sample=2/5
  rw [valueMax]; norm_num [sample]

#print axioms canonicalFeatures
#print axioms determinedByFeatures
#print axioms canonicalScore
#print axioms model
#print axioms modelStrict
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0863
