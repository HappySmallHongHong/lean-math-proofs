import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2023-nov-gutsQ6.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/solutions.pdf#page=3
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1835
open BigOperators

abbrev Choices := Fin 5 → Fin 6
def pattern (t:Fin 10) (i:Fin 5) : ℕ := (([[0, 0, 0, 6, 6], [1, 1, 6, 0, 6], [2, 2, 6, 6, 0], [3, 6, 1, 1, 6], [4, 6, 2, 6, 1], [5, 6, 6, 2, 2], [6, 3, 3, 3, 6], [6, 4, 4, 6, 3], [6, 5, 6, 4, 4], [6, 6, 5, 5, 5]] : List (List ℕ))[t.val]!)[i.val]!
def event (t:Fin 10) (v:Choices) : Prop := ∀ i:Fin 5,pattern t i<6→(v i).val=pattern t i
instance (t:Fin 10) (v:Choices) : Decidable (event t v) := by unfold event; infer_instance
theorem conflict : ∀ t u:Fin 10,t≠u→∃ i:Fin 5,pattern t i<6∧pattern u i<6∧pattern t i≠pattern u i := by decide
theorem disjoint (t u:Fin 10) (hne:t≠u) (v:Choices) : ¬(event t v ∧ event u v) := by
  rintro ⟨h1,h2⟩
  rcases conflict t u hne with ⟨i,hi,hj,hneq⟩
  exact hneq ((h1 i hi).symm.trans (h2 i hj))
def free (t:Fin 10) : Finset (Fin 5) := Finset.univ.filter fun i=>pattern t i=6
theorem free_card : ∀ t:Fin 10,(free t).card=2 := by decide
theorem bounded : ∀ t:Fin 10,∀ i:Fin 5,pattern t i≤6 := by decide
def fill (t:Fin 10) (v: {i // i∈free t} → Fin 6) : Choices := fun i =>
 if h:i∈free t then v ⟨i,h⟩ else ⟨pattern t i,by have hb:=bounded t i; simp [free] at h; omega⟩
theorem fill_event (t:Fin 10) (v:{i // i∈free t}→Fin 6) : event t (fill t v) := by
  intro i hi
  have hn:i∉free t:=by simp [free]; omega
  simp [fill,hn]
def equivEvent (t:Fin 10) : ({i // i∈free t}→Fin 6) ≃ {v:Choices // event t v} where
 toFun v := ⟨fill t v,fill_event t v⟩
 invFun v := fun i=>v.val i.val
 left_inv v := by funext i; simp [fill,i.property]
 right_inv v := by
  apply Subtype.ext; funext i
  by_cases hi:i∈free t
  · simp [fill,hi]
  · have hb:pattern t i<6:=by have hh:=bounded t i; simp [free] at hi; omega
    apply Fin.ext; simp [fill,hi,v.property i hb]
theorem event_card (t:Fin 10) : Fintype.card {v:Choices // event t v}=36 := by
  rw [←Fintype.card_congr (equivEvent t),Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,free_card]
  decide
def success (v:Choices) : Prop := ∃ t:Fin 10,event t v
instance (v:Choices) : Decidable (success v) := by unfold success; infer_instance
noncomputable def successEquiv : (Σ t:Fin 10,{v:Choices // event t v}) ≃ {v:Choices // success v} :=
  Equiv.ofBijective (fun p=>⟨p.2.val,⟨p.1,p.2.property⟩⟩) (by
    constructor
    · rintro ⟨t,v⟩ ⟨u,w⟩ he
      have hvw:v.val=w.val:=congrArg Subtype.val he
      have ht:t=u:=by
        by_contra hn
        exact disjoint t u hn v.val ⟨v.property,hvw.symm ▸ w.property⟩
      subst u
      have e:v=w:=Subtype.ext hvw
      subst w
      rfl
    · intro v
      rcases v.property with ⟨t,h⟩
      exact ⟨⟨t,⟨v.val,h⟩⟩,Subtype.ext rfl⟩)
theorem total : Fintype.card {v:Choices // success v}=360 := by
  rw [←Fintype.card_congr successEquiv,Fintype.card_sigma]
  simp only [event_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
theorem probability : (360:ℚ)/6^5=5/108 := by norm_num
#print axioms conflict
#print axioms disjoint
#print axioms free_card
#print axioms bounded
#print axioms fill_event
#print axioms event_card
#print axioms total
#print axioms probability
end LeanMathProofs.Range1801_1850.N1835
