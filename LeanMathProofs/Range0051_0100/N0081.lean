import Lean
set_option autoImplicit false
/-!
# Gärtner–Matoušek–Rüst–Škovroň violator spaces
Source: https://arxiv.org/abs/cs/0606087
The ground set is finite (enumerated by a list); consistency and locality
are assumptions. Derive the interval property: if endpoints have the
same violators, so does every intermediate set.
-/
namespace LeanMathProofs.Range0051_0100.N0081
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x
def Disjoint {α : Type} (A B : α → Prop) := ∀ x, A x → B x → False

structure Space (α : Type) where
  ground : List α
  exhaustive : ∀ x, x ∈ ground
  V : (α → Prop) → α → Prop
  consistency : ∀ A, Disjoint A (V A)
  locality : ∀ A B, Sub A B → Disjoint B (V A) → V B = V A

theorem interval {α : Type} (S : Space α) (A B C : α → Prop)
    (hAB : Sub A B) (hBC : Sub B C) (hAC : S.V A = S.V C) :
    S.V B = S.V A := by
  apply S.locality A B hAB
  intro x hx hv
  apply S.consistency C x (hBC x hx)
  rw [← hAC]
  exact hv

def model : Space Bool where
  ground := [false,true]
  exhaustive := by intro x; cases x <;> simp
  V := fun A x => ¬ A x
  consistency := by intro A x ha hn; exact hn ha
  locality := by
    intro A B hs hd
    funext x
    apply propext
    constructor
    · intro h ha; exact h (hs x ha)
    · intro h hb; exact hd x hb h

#print axioms interval
#print axioms model
end LeanMathProofs.Range0051_0100.N0081
