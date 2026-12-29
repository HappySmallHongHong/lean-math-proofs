import Lean
/- Source: https://philpapers.org/archive/STEASS-4.pdf#page=3
Disjoint Union Consistency on the full domain (including empty menu, whose
choice is empty). Prove contraction consistency.
Identity choice is a model. -/
namespace LeanMathProofs.Range0101_0150.N0105
def union {α} (A B : α → Prop) := fun x => A x ∨ B x
def diff {α} (A B : α → Prop) := fun x => A x ∧ ¬ B x
structure DUC (α : Type) where
  choose : (α → Prop) → α → Prop
  contraction : ∀ A x, choose A x → A x
  nonempty : ∀ A, (∃ x, A x) → ∃ x, choose A x
  rule : ∀ A B, (∀ x, ¬ (A x ∧ B x)) →
      choose (union A B) = choose A ∨ choose (union A B) = choose B ∨
      choose (union A B) = union (choose A) (choose B)
theorem alpha {α} (C : DUC α) (A B : α → Prop) (h : ∀ x, A x → B x)
    (x : α) (hx : A x) (hc : C.choose B x) : C.choose A x := by
  have e : union A (diff B A) = B := by
    funext y; apply propext
    constructor
    · intro hy; exact hy.elim (h y) And.left
    · intro hy; by_cases ha : A y
      · exact Or.inl ha
      · exact Or.inr ⟨hy,ha⟩
  have hdisj : ∀ y, ¬ (A y ∧ diff B A y) := by intro y hy; exact hy.2.2 hy.1
  have hr := C.rule A (diff B A) hdisj
  rw [e] at hr
  have impossible : ¬ C.choose (diff B A) x := by
    intro hh; exact (C.contraction _ _ hh).2 hx
  rcases hr with (hA|hB|hU)
  · rwa [hA] at hc
  · exact False.elim (impossible (hB ▸ hc))
  · rw [hU] at hc
    exact hc.elim id (fun h' => False.elim (impossible h'))
def model : DUC Bool where
  choose := id
  contraction := by intro A x h; exact h
  nonempty := by intro A h; exact h
  rule := by intro A B h; exact Or.inr (Or.inr rfl)
#print axioms alpha
#print axioms model
end LeanMathProofs.Range0101_0150.N0105
