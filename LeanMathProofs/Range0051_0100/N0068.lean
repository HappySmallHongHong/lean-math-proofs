import Lean
set_option autoImplicit false
/-!
# Plott path-independent choice
Source: https://authors.library.caltech.edu/records/besvk-pqy14
Finite ground set, nonempty-preserving and contracting choice, and
path independence C(A∪B)=C(C(A)∪C(B)). Derive idempotence and early
selection for just one of two menus, and contraction consistency.
-/
namespace LeanMathProofs.Range0051_0100.N0068
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x
def Union {α : Type} (A B : α → Prop) : α → Prop := fun x => A x ∨ B x

structure Choice (α : Type) where
  ground : List α
  exhaustive : ∀ x, x ∈ ground
  C : (α → Prop) → α → Prop
  contractive : ∀ A, Sub (C A) A
  nonempty : ∀ A, (∃ x, A x) → ∃ x, C A x
  path_independent : ∀ A B, C (Union A B) = C (Union (C A) (C B))

theorem aux_self_union {α : Type} (A : α → Prop) : Union A A = A := by
  funext x; apply propext; exact ⟨fun h => h.elim id id, Or.inl⟩

theorem idem {α : Type} (P : Choice α) (A : α → Prop) : P.C (P.C A) = P.C A := by
  have h := P.path_independent A A
  rw [aux_self_union, aux_self_union] at h
  exact h.symm

theorem early_selection {α : Type} (P : Choice α) (A B : α → Prop) :
    P.C (Union (P.C A) B) = P.C (Union A B) := by
  calc
    _ = P.C (Union (P.C (P.C A)) (P.C B)) := P.path_independent _ _
    _ = P.C (Union (P.C A) (P.C B)) := by rw [idem]
    _ = _ := (P.path_independent A B).symm

/-- A chosen element that remains available after shrinking the menu is still chosen. -/
theorem substitutes {α : Type} (P : Choice α) (A B : α → Prop) (hs : Sub B A)
    (x : α) (hx : P.C A x) (hB : B x) : P.C B x := by
  classical
  let D : α → Prop := fun y => A y ∧ ¬ B y
  have hU : Union B D = A := by
    funext y
    apply propext
    constructor
    · intro h
      exact h.elim (hs y) And.left
    · intro h
      by_cases hb : B y
      · exact Or.inl hb
      · exact Or.inr ⟨h,hb⟩
  have hp := P.path_independent B D
  rw [hU] at hp
  rw [hp] at hx
  have hu := P.contractive (Union (P.C B) (P.C D)) x hx
  rcases hu with h | h
  · exact h
  · exact False.elim ((P.contractive D x h).2 hB)

def identityModel : Choice Bool where
  ground := [false,true]
  exhaustive := by intro x; cases x <;> simp
  C := id
  contractive := by intro A x h; exact h
  nonempty := by intro A h; exact h
  path_independent := by intro A B; rfl

#print axioms idem
#print axioms early_selection
#print axioms substitutes
#print axioms identityModel
end LeanMathProofs.Range0051_0100.N0068
