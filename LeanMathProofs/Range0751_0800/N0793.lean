import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
/-! Prenowitz join spaces; Leoreanu, An example of a join space
associated with a relation, p.79:
https://www.eiris.it/ojs/index.php/ratiomathematica/issue/download/RM142003/pdf_2 .
The proposition constructs a join space from the union of fibers of a map.
-/
namespace LeanMathProofs.Range0751_0800.N0793
variable {α β : Type*}
structure IsJoin (J : α → α → α → Prop) : Prop where
  nonempty : Nonempty α
  output : ∀ a b, ∃ c, J a b c
  comm : ∀ a b c, J a b c ↔ J b a c
  assoc : ∀ a b c x, (∃ u, J a b u ∧ J u c x) ↔ ∃ v, J b c v ∧ J a v x
  reproduce : ∀ a c, ∃ b, J a b c
  transposition : ∀ a b c d, (∃ x, J b x a ∧ J d x c) →
    ∃ y, J a d y ∧ J b c y

def FiberJoin (f : α → β) (a b c : α) := f c=f a ∨ f c=f b

-- Leoreanu's proposition, with arbitrary map; onto is unnecessary
-- because the union ranges over the domain, not the codomain.
theorem fiber_model (f : α → β) [Nonempty α] : IsJoin (FiberJoin f) where
  nonempty := inferInstance
  output := fun a _ => ⟨a,Or.inl rfl⟩
  comm := fun _ _ _ => or_comm
  assoc := by
    intro a b c x
    unfold FiberJoin
    constructor
    · rintro ⟨u,hu,hx⟩
      rcases hx with hx|hx
      · rcases hu with hu|hu
        · exact ⟨b,Or.inl rfl,Or.inl (hx.trans hu)⟩
        · exact ⟨b,Or.inl rfl,Or.inr (hx.trans hu)⟩
      · exact ⟨c,Or.inr rfl,Or.inr hx⟩
    · rintro ⟨v,hv,hx⟩
      rcases hx with hx|hx
      · exact ⟨a,Or.inl rfl,Or.inl hx⟩
      · rcases hv with hv|hv
        · exact ⟨b,Or.inr rfl,Or.inl (hx.trans hv)⟩
        · exact ⟨a,Or.inl rfl,Or.inr (hx.trans hv)⟩
  reproduce := fun _ c => ⟨c,Or.inr rfl⟩
  transposition := by
    rintro a b c d ⟨x,ha,hc⟩
    unfold FiberJoin at *
    rcases ha with ha|ha
    · exact ⟨a,Or.inl rfl,Or.inl ha⟩
    · rcases hc with hc|hc
      · exact ⟨c,Or.inr hc,Or.inr rfl⟩
      · exact ⟨a,Or.inl rfl,Or.inr (ha.trans hc.symm)⟩

def f3 (a : Fin 3) : Bool := a.val=2
theorem finite_model : IsJoin (FiberJoin f3) := fiber_model f3
theorem genuinely_multivalued :
    FiberJoin f3 0 0 0 ∧ FiberJoin f3 0 0 1 ∧ ¬ FiberJoin f3 0 0 2 := by
  unfold FiberJoin f3
  decide

#print axioms fiber_model
#print axioms finite_model
#print axioms genuinely_multivalued
end LeanMathProofs.Range0751_0800.N0793
