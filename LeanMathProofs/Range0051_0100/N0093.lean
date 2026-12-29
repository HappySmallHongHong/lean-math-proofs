import Lean
/- Source: https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/some_philosophical_reflections_on_definetts_thought_432.pdf#page=13
De Finetti finite qualitative probability with disjoint-union cancellation,
on a full Boolean event algebra. Prove event inclusion implies preference. -/
namespace LeanMathProofs.Range0051_0100.N0093
def union {α} (A B : α → Prop) := fun x => A x ∨ B x
def disjoint {α} (A B : α → Prop) := ∀ x, ¬ (A x ∧ B x)
structure QP (α : Type) where
  ge : (α → Prop) → (α → Prop) → Prop
  total : ∀ A B, ge A B ∨ ge B A
  trans : ∀ A B C, ge A B → ge B C → ge A C
  minimum : ∀ A, ge A (fun _ => False)
  nontrivial : ¬ ge (fun _ => False) (fun _ => True)
  cancel : ∀ A B C, disjoint A C → disjoint B C →
    (ge A B ↔ ge (union A C) (union B C))
theorem inclusion {α} (P : QP α) (A B : α → Prop) (h : ∀ x, A x → B x) :
    P.ge B A := by
  let D := fun x => B x ∧ ¬ A x
  have d1 : disjoint D A := by intro x hx; exact hx.1.2 hx.2
  have d2 : disjoint (fun _ : α => False) A := by intro x hx; exact hx.1
  have hge := (P.cancel D (fun _ => False) A d1 d2).mp (P.minimum D)
  have e1 : union D A = B := by
    funext x; apply propext
    constructor
    · intro hx; exact hx.elim And.left (h x)
    · intro hx
      by_cases ha : A x
      · exact Or.inr ha
      · exact Or.inl ⟨hx,ha⟩
  have e2 : union (fun _ : α => False) A = A := by
    funext x; apply propext; exact ⟨fun hx => hx.elim False.elim id,Or.inr⟩
  simpa only [e1,e2] using hge
def pointModel : QP Bool where
  ge A B := B true → A true
  total := by intro A B; by_cases ha : A true
              · exact Or.inl (fun _ => ha)
              · exact Or.inr (fun h => False.elim (ha h))
  trans := by intro A B C h₁ h₂ h; exact h₁ (h₂ h)
  minimum := by intro A h; exact False.elim h
  nontrivial := by intro h; exact h True.intro
  cancel := by
    intro A B C ha hb
    constructor
    · intro h hx; exact hx.elim (fun hB => Or.inl (h hB)) Or.inr
    · intro h hB
      exact (h (Or.inl hB)).elim id (fun hC => False.elim (hb true ⟨hB,hC⟩))
#print axioms inclusion
#print axioms pointModel
end LeanMathProofs.Range0051_0100.N0093
