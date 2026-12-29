import Lean
/- Source: https://apollo.inf.upol.cz/~urbanec/teaching/2021/data2/files/armstrong.pdf
Armstrong's dependency rules, abstracted to predicates on attribute sets.
Derive union and pseudotransitivity; implication-of-agreement model. -/
namespace LeanMathProofs.Range0051_0100.N0083
def union {α} (A B : α → Prop) := fun x => A x ∨ B x
structure FD (α : Type) where
  dep : (α → Prop) → (α → Prop) → Prop
  refl : ∀ A B, (∀ x, B x → A x) → dep A B
  aug : ∀ A B C, dep A B → dep (union A C) (union B C)
  trans : ∀ A B C, dep A B → dep B C → dep A C
theorem pseudotrans {α} (D : FD α) (A B C E : α → Prop)
    (h : D.dep A B) (h' : D.dep (union B C) E) :
    D.dep (union A C) E :=
  D.trans _ _ _ (D.aug A B C h) h'
theorem unionRule {α} (D : FD α) (A B C : α → Prop)
    (h : D.dep A B) (h' : D.dep A C) : D.dep A (union B C) := by
  have hAA : union A A = A := by
    funext x; apply propext; exact ⟨fun h => h.elim id id, Or.inl⟩
  have hBA : D.dep A (union B A) := by simpa only [hAA] using D.aug A B A h
  have hc : D.dep (union B A) (union A B) := D.refl _ _ (fun x h => h.elim Or.inr Or.inl)
  have ht : D.dep (union A B) (union C B) := D.aug A C B h'
  have hf : D.dep (union C B) (union B C) := D.refl _ _ (fun x h => h.elim Or.inr Or.inl)
  exact D.trans _ _ _ hBA (D.trans _ _ _ hc (D.trans _ _ _ ht hf))
def model {α β : Type} (Rows : (α → β) → Prop) : FD α where
  dep A B := ∀ f g, Rows f → Rows g → (∀ x, A x → f x = g x) → ∀ x, B x → f x = g x
  refl := by intro A B h f g hf hg hA x hx; exact hA x (h x hx)
  aug := by
    intro A B C h f g hf hg hAC x hx
    exact hx.elim (h f g hf hg (fun z hz => hAC z (Or.inl hz)) x) (fun hz => hAC x (Or.inr hz))
  trans := by intro A B C h₁ h₂ f g hf hg hag; exact h₂ f g hf hg (h₁ f g hf hg hag)
#print axioms pseudotrans
#print axioms unionRule
#print axioms model
end LeanMathProofs.Range0051_0100.N0083
