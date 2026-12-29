import Lean

/-!
# Čech closure spaces
Source: https://u.cs.biu.ac.il/~tsaban/SPMC07/Mrsevic.pdf
The empty-set, extensive and binary-union axioms are hypotheses; derive
monotonicity. Exhibit a closure satisfying these axioms which fails
idempotence, so that the Kuratowski fourth axiom is independent in this sense.
-/
namespace LeanMathProofs.Range0001_0050.N0027
structure Cech (α : Type) where
  cl : (α → Prop) → α → Prop
  empty : ∀ x, ¬ cl (fun _ => False) x
  extensive : ∀ A x, A x → cl A x
  union : ∀ A B x, cl (fun y => A y ∨ B y) x ↔ cl A x ∨ cl B x

variable {α : Type} (C : Cech α)
theorem monotone (A B : α → Prop) (h : ∀ x, A x → B x)
    (x : α) (hx : C.cl A x) : C.cl B x := by
  have hAB : (fun y => A y ∨ B y) = B := by
    funext y
    apply propext
    exact ⟨fun hy => hy.elim (h y) id, Or.inr⟩
  have hr := (C.union A B x).mpr (Or.inl hx)
  rwa [hAB] at hr

def successorModel : Cech Nat where
  cl A x := A x ∨ ∃ y, A y ∧ x = y + 1
  empty := by intro x h; cases h with
    | inl h => exact h
    | inr h => obtain ⟨_, hf, _⟩ := h; exact hf
  extensive := by intro A x h; exact Or.inl h
  union := by
    intro A B x
    constructor
    · intro h
      rcases h with (h | ⟨y, hy, e⟩)
      · cases h with
        | inl ha => exact Or.inl (Or.inl ha)
        | inr hb => exact Or.inr (Or.inl hb)
      · cases hy with
        | inl ha => exact Or.inl (Or.inr ⟨y, ha, e⟩)
        | inr hb => exact Or.inr (Or.inr ⟨y, hb, e⟩)
    · intro h
      rcases h with (ha | hb)
      · rcases ha with (ha | ⟨y, ha, e⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ⟨y, Or.inl ha, e⟩
      · rcases hb with (hb | ⟨y, hb, e⟩)
        · exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨y, Or.inr hb, e⟩

theorem not_idempotent :
    ∃ (A : Nat → Prop) (x : Nat),
      successorModel.cl (successorModel.cl A) x ∧ ¬ successorModel.cl A x := by
  refine ⟨fun y => y = 0, 2, ?_, ?_⟩
  · exact Or.inr ⟨1, Or.inr ⟨0, rfl, rfl⟩, rfl⟩
  · intro h
    change 2 = 0 ∨ ∃ y : Nat, y = 0 ∧ 2 = y + 1 at h
    rcases h with (h | ⟨y, hy, hz⟩) <;> omega

#print axioms monotone
#print axioms successorModel
#print axioms not_idempotent
end LeanMathProofs.Range0001_0050.N0027
