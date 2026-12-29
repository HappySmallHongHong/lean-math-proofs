import Lean
set_option autoImplicit false
/-!
# Császár generalized topology
Source: https://www.researchgate.net/publication/267466381_On_convergence_in_generalized_topology
An arbitrary-union-closed family containing the empty set is assumed;
the whole space and finite intersections need not be open. Its largest-open-
subset interior operator is contractive, monotone, and idempotent.
-/
namespace LeanMathProofs.Range0051_0100.N0060
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x

structure GT (α : Type) where
  IsOpen : (α → Prop) → Prop
  empty : IsOpen (fun _ => False)
  union_closed : ∀ family : (α → Prop) → Prop,
    (∀ U, family U → IsOpen U) →
    IsOpen (fun x => ∃ U, family U ∧ U x)

def interior {α : Type} (G : GT α) (A : α → Prop) : α → Prop :=
  fun x => ∃ U, (G.IsOpen U ∧ Sub U A) ∧ U x

theorem internal_open {α : Type} (G : GT α) (A : α → Prop) : G.IsOpen (interior G A) :=
  G.union_closed (fun U => G.IsOpen U ∧ Sub U A) (fun _ h => h.1)

theorem contractive {α : Type} (G : GT α) (A : α → Prop) : Sub (interior G A) A := by
  intro x ⟨U, hU, hx⟩
  exact hU.2 x hx

theorem interior_monotone {α : Type} (G : GT α) (A B : α → Prop) (h : Sub A B) :
    Sub (interior G A) (interior G B) := by
  intro x ⟨U, hU, hx⟩
  exact ⟨U, ⟨hU.1, fun y hy => h y (hU.2 y hy)⟩, hx⟩

theorem interior_idem {α : Type} (G : GT α) (A : α → Prop) :
    interior G (interior G A) = interior G A := by
  funext x
  apply propext
  constructor
  · exact contractive G (interior G A) x
  · intro h
    exact ⟨interior G A, ⟨internal_open G A, fun _ hz => hz⟩, h⟩

def notFullModel : GT Bool where
  IsOpen := fun U => ∀ x, U x → x = false
  empty := by intro x h; exact False.elim h
  union_closed := by
    intro family h x hx
    obtain ⟨U,hU,hx⟩ := hx
    exact h U hU x hx

theorem whole_not_open : ¬ notFullModel.IsOpen (fun _ => True) := by
  intro h
  have hf := h true True.intro
  contradiction

#print axioms interior_idem
#print axioms interior_monotone
#print axioms whole_not_open
#print axioms notFullModel
end LeanMathProofs.Range0051_0100.N0060
