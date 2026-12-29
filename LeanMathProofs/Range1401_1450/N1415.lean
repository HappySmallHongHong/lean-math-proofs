import Mathlib
namespace LeanMathProofs.Range1401_1450.N1415
open Set
def linked {X : Type} (U : Set (Set X)) : Prop :=
  ∀ A ∈ U, ∀ B ∈ U, (A ∩ B).Nonempty
def maximalLinked {X : Type} (U : Set (Set X)) : Prop :=
  linked U ∧ ∀ V, linked V → U ⊆ V → V ⊆ U
def upset {X : Type} (U : Set (Set X)) : Prop :=
  ∀ A ∈ U, ∀ B, A ⊆ B → B ∈ U
def complementary {X : Type} (U : Set (Set X)) : Prop :=
  ∀ A : Set X, (A ∈ U ↔ Aᶜ ∉ U)
theorem insert_linked {X : Type} {U : Set (Set X)} {A : Set X}
    (hU : linked U) (ha : A.Nonempty) (h : ∀ B ∈ U, (A ∩ B).Nonempty) :
    linked (insert A U) := by
  intro B hb C hc
  rcases Set.mem_insert_iff.mp hb with hB|hB
  · rcases Set.mem_insert_iff.mp hc with hC|hC
    · rw [hB,hC]; simpa
    · rw [hB]; exact h C hC
  · rcases Set.mem_insert_iff.mp hc with hC|hC
    · rw [hC,inter_comm]; exact h B hB
    · exact hU B hB C hC
theorem maximal_linked_characterization {X : Type} [Fintype X] [Nonempty X]
    (U : Set (Set X)) : maximalLinked U ↔ upset U ∧ complementary U := by
  classical
  constructor
  · rintro ⟨hl,hm⟩
    have hUp : upset U := by
      intro A hA B hab
      have hB : B.Nonempty := by
        obtain ⟨x,hx,_⟩ := hl A hA A hA
        exact ⟨x,hab hx⟩
      apply hm (insert B U) (insert_linked hl hB ?_) (subset_insert _ _) (mem_insert _ _)
      intro C hC
      obtain ⟨x,hx,hxc⟩ := hl A hA C hC
      exact ⟨x,hab hx,hxc⟩
    have hUniv : (univ : Set X) ∈ U := by
      have hnon : (univ : Set X).Nonempty := ⟨Classical.choice inferInstance, trivial⟩
      apply hm (insert univ U) (insert_linked hl hnon ?_) (subset_insert _ _) (mem_insert _ _)
      intro B hB
      obtain ⟨x,hx,_⟩ := hl B hB B hB
      exact ⟨x,trivial,hx⟩
    refine ⟨hUp, ?_⟩
    intro A
    constructor
    · intro ha hc
      obtain ⟨x,hx,hxc⟩ := hl A ha Aᶜ hc
      exact hxc hx
    · intro hc
      have ht : ∀ B ∈ U, (A ∩ B).Nonempty := by
        intro B hb
        by_cases hs : (A ∩ B).Nonempty
        · exact hs
        · exfalso
          apply hc (hUp B hb Aᶜ ?_)
          intro b hbb hba
          exact hs ⟨b,hba,hbb⟩
      have hA : A.Nonempty := by
        obtain ⟨x,hxa,_⟩ := ht univ hUniv
        exact ⟨x,hxa⟩
      exact hm (insert A U) (insert_linked hl hA ht) (subset_insert _ _) (mem_insert _ _)
  · rintro ⟨hu,hc⟩
    have hl : linked U := by
      intro A ha B hb
      by_cases hs : (A ∩ B).Nonempty
      · exact hs
      · exfalso
        have hab : B ⊆ Aᶜ := by
          intro x hxb hxa
          exact hs ⟨x,hxa,hxb⟩
        exact (hc A).mp ha (hu B hb _ hab)
    refine ⟨hl,?_⟩
    intro V hv huv A ha
    by_contra hna
    have hcomp : Aᶜ ∈ U := by
      by_contra hh
      exact hna ((hc A).mpr hh)
    obtain ⟨x,hxa,hxc⟩ := hv A ha Aᶜ (huv hcomp)
    exact hxc hxa
#print axioms insert_linked
#print axioms maximal_linked_characterization
end LeanMathProofs.Range1401_1450.N1415
