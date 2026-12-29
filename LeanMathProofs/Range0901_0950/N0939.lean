import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Deegan–Packel power index (1978), axioms EFF/NP/SYM/DPM as restated
in "Mergeable weighted majority games and characterizations of some power
indices", Annals of Operations Research, DOI10.1007/s10479-023-05340-3, §2.
Every nontrivial finite simple game is represented by its antichain of
nonempty minimal winning coalitions. DPM states count-weighted merging
of disjoint compatible coalition families. We prove full formula and
existence on this representation, not just a fixed player count. -/
open BigOperators
namespace LeanMathProofs.Range0901_0950.N0939
variable {P : Type*} [Fintype P] [DecidableEq P]
abbrev Game (P : Type*) := Finset (Finset P)
def Valid (g : Game P) : Prop := g.Nonempty ∧
  (∀ C∈g, (C : Finset P).Nonempty) ∧ (∀ C∈g,∀ D∈g, C⊆D→C=D)

structure Power (P : Type*) [Fintype P] [DecidableEq P] where
  score : Game P→P→ℝ
  efficient : ∀ g, Valid g→∑ i, score g i=1
  nullPlayer : ∀ g, Valid g→∀ i,(∀ C∈g,i∉C)→score g i=0
  symmetric : ∀ g, Valid g→∀ i j,(∀ C∈g,i∈C↔j∈C)→score g i=score g j
  merge : ∀ g h, Valid g→Valid h→Disjoint g h→Valid (g∪h)→∀ i,
    ((g∪h).card : ℝ)*score (g∪h) i=(g.card:ℝ)*score g i+(h.card:ℝ)*score h i

omit [Fintype P] [DecidableEq P] in
theorem singletonValid (C : Finset P) (h : C.Nonempty) : Valid ({C}:Game P) := by
  refine ⟨Finset.singleton_nonempty _,?_,?_⟩
  · intro D hD; simpa using (Finset.mem_singleton.mp hD ▸ h)
  · intro D hD E hE _
    exact (Finset.mem_singleton.mp hD).trans (Finset.mem_singleton.mp hE).symm

theorem singletonFormula (F : Power P) (C : Finset P) (hC : C.Nonempty) (i : P) :
    F.score {C} i=if i∈C then 1/(C.card:ℝ) else 0 := by
  have hv := singletonValid C hC
  by_cases hi : i∈C
  · rw [if_pos hi]
    have hs : ∑ j ∈ C,F.score {C} j=∑ j : P,F.score {C} j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hj'
      apply F.nullPlayer _ hv j
      intro D hD
      rwa [Finset.mem_singleton.mp hD]
    have hs' : ∑ j ∈ C,F.score {C} j=(C.card : ℝ)*F.score {C} i := by
      calc
        _ = ∑ _ ∈ C,F.score {C} i := Finset.sum_congr rfl (by
          intro j hj
          exact F.symmetric _ hv j i (by intro D hD; rw [Finset.mem_singleton.mp hD]; simp [hj,hi]))
        _ = _ := by simp
    rw [hs',F.efficient _ hv] at hs
    have hp : (C.card:ℝ)≠0 := by exact_mod_cast (Finset.card_ne_zero.mpr hC)
    apply (eq_div_iff hp).2
    linarith
  · rw [if_neg hi]
    exact F.nullPlayer _ hv i (by intro D hD; rwa [Finset.mem_singleton.mp hD])

noncomputable def summand (C : Finset P) (i : P) : ℝ := if i∈C then 1/(C.card:ℝ) else 0
noncomputable def formula (g : Game P) (i : P) : ℝ := (∑ C∈g,summand C i)/(g.card:ℝ)

theorem unique (F : Power P) (g : Game P) (hg : Valid g) (i : P) :
    F.score g i=formula g i := by
  induction g using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hg.1)
  | @insert C g hCg ih =>
    have hC := hg.2.1 C (Finset.mem_insert_self _ _)
    by_cases h : g.Nonempty
    · have hG : Valid g := ⟨h,
        fun D hD => hg.2.1 D (Finset.mem_insert_of_mem hD),
        fun D hD E hE => hg.2.2 D (Finset.mem_insert_of_mem hD) E (Finset.mem_insert_of_mem hE)⟩
      have hdis : Disjoint ({C}:Game P) g := Finset.disjoint_singleton_left.mpr hCg
      have hm := F.merge {C} g (singletonValid C hC) hG hdis (by simpa using hg) i
      rw [←Finset.insert_eq] at hm
      rw [singletonFormula F C hC i,ih hG] at hm
      simp only [Finset.card_singleton,Nat.cast_one,one_mul] at hm
      have hpos : (g.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr h
      have hpos' : ((insert C g).card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hg.1
      unfold formula at hm ⊢
      rw [Finset.sum_insert hCg]
      have hcancel : (g.card:ℝ)*((∑ x∈g,summand x i)/(g.card:ℝ))=∑ x∈g,summand x i := by field_simp
      rw [hcancel] at hm
      apply (eq_div_iff hpos').2
      change F.score (insert C g) i * (↑(insert C g).card : ℝ) = (if i∈C then 1/(C.card:ℝ) else 0)+ ∑ x∈g,summand x i
      nlinarith [hm]
    · have he : g=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst g
      rw [Finset.insert_empty,singletonFormula F C hC]
      simp [formula,summand]

theorem sumSummand (C : Finset P) (hC : C.Nonempty) : ∑ i : P,summand C i=1 := by
  have he : ∑ i ∈ C,summand C i=∑ i : P,summand C i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hi'
    simp [summand,hi']
  rw [←he]
  have hh : ∑ i∈C,summand C i=∑ _∈C, (1/(C.card:ℝ)) :=
    Finset.sum_congr rfl (by intro i hi; simp [summand,hi])
  rw [hh]
  simp
  have hp : (C.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hC
  field_simp

noncomputable def model : Power P where
  score := formula
  efficient := by
    intro g hg
    unfold formula
    rw [←Finset.sum_div,Finset.sum_comm]
    have hs : ∑ C∈g,∑ i : P,summand C i=∑ _∈g,(1:ℝ) :=
      Finset.sum_congr rfl (fun C hC=>sumSummand C (hg.2.1 C hC))
    rw [hs]
    simp
    have hp : (g.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hg.1
    field_simp
  nullPlayer := by
    intro g hg i hi
    unfold formula
    have h : ∑ C∈g,summand C i=0 :=
      Finset.sum_eq_zero (fun C hC=>by simp [summand,hi C hC])
    simp [h]
  symmetric := by
    intro g hg i j h
    unfold formula
    congr 1
    exact Finset.sum_congr rfl (fun C hC=>by simp [summand,h C hC])
  merge := by
    intro g h hg hh hd hu i
    unfold formula
    have hp : (g.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hg.1
    have hp' : (h.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hh.1
    have hp'' : ((g∪h).card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hu.1
    rw [Finset.sum_union hd]
    field_simp

def sampleGame : Game (Fin 3) := {{0,1},{0,2}}
theorem sampleValid : Valid sampleGame := by
  refine ⟨by decide, ?_,?_⟩
  · intro C hC; have hh : C={0,1} ∨ C={0,2} := by simpa [sampleGame] using hC
    rcases hh with rfl|rfl <;> decide
  · intro C hC D hD hsub
    have h1 : C={0,1} ∨ C={0,2} := by simpa [sampleGame] using hC
    have h2 : D={0,1} ∨ D={0,2} := by simpa [sampleGame] using hD
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> first | rfl | contradiction

theorem samplePower : (model (P:=Fin 3)).score sampleGame 0=1/2 ∧
    (model (P:=Fin 3)).score sampleGame 1=1/4 := by
  have h : ({0,1}:Finset (Fin 3)) ∉ ({ {0,2} }:Game (Fin 3)) := by decide
  norm_num [model,formula,sampleGame,summand,Finset.sum_insert h,Finset.card_insert_of_not_mem h]; norm_num [show ({0,2}:Finset (Fin 3)).card=2 by decide,show (1:Fin 3)≠2 by decide]

#print axioms singletonValid
#print axioms singletonFormula
#print axioms unique
#print axioms sumSummand
#print axioms model
#print axioms sampleValid
#print axioms samplePower
end LeanMathProofs.Range0901_0950.N0939
