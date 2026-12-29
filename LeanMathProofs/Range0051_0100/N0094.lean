import Lean
/- Source: https://rendiconti.dmi.units.it/volumi/44/050.pdf#page=6
Contact Boolean algebra axioms specialized to the powerset Boolean algebra.
Prove that a contact relation is monotone in both coordinates. -/
namespace LeanMathProofs.Range0051_0100.N0094
def union {α} (A B : α → Prop) := fun x => A x ∨ B x
def sub {α} (A B : α → Prop) := ∀ x, A x → B x
structure Contact (α : Type) where
  C : (α → Prop) → (α → Prop) → Prop
  self : ∀ A, (∃ x, A x) → C A A
  nonempty : ∀ A B, C A B → (∃ x, A x) ∧ (∃ y, B y)
  symm : ∀ A B, C A B → C B A
  add : ∀ A B D, C A (union B D) ↔ C A B ∨ C A D
theorem monoRight {α} (C : Contact α) (A B D : α → Prop)
    (h : sub B D) (hc : C.C A B) : C.C A D := by
  have e : union B D = D := by
    funext x; apply propext; exact ⟨fun h' => h'.elim (h x) id, Or.inr⟩
  have h' := (C.add A B D).mpr (Or.inl hc)
  simpa only [e] using h'
theorem monoBoth {α} (C : Contact α) (A B D E : α → Prop)
    (ha : sub A D) (hb : sub B E) (h : C.C A B) : C.C D E :=
  monoRight C D B E hb (C.symm _ _ (monoRight C B A D ha (C.symm _ _ h)))
def overlap : Contact Bool where
  C A B := ∃ x, A x ∧ B x
  self := by intro A h; obtain ⟨x,hx⟩ := h; exact ⟨x,hx,hx⟩
  nonempty := by intro A B h; obtain ⟨x,hx,hy⟩ := h; exact ⟨⟨x,hx⟩,⟨x,hy⟩⟩
  symm := by intro A B h; obtain ⟨x,hx,hy⟩ := h; exact ⟨x,hy,hx⟩
  add := by
    intro A B D
    constructor
    · rintro ⟨x,hx,(hB|hD)⟩
      · exact Or.inl ⟨x,hx,hB⟩
      · exact Or.inr ⟨x,hx,hD⟩
    · rintro (⟨x,hx,hB⟩|⟨x,hx,hD⟩)
      · exact ⟨x,hx,Or.inl hB⟩
      · exact ⟨x,hx,Or.inr hD⟩
#print axioms monoRight
#print axioms monoBoth
#print axioms overlap
end LeanMathProofs.Range0051_0100.N0094
