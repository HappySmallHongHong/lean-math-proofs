import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic
namespace Lean60.Batch12.HemiimplicativeSemilattice
/-- Definition 1.2, On a symmetrization of hemiimplicative semilattices,
https://arxiv.org/abs/1611.09589. Bounded means a top in this definition. -/
structure Laws (α : Type*) [SemilatticeInf α] [OrderTop α] where
  imp : α → α → α
  refl : ∀ a, imp a a = ⊤
  halfAdj : ∀ a b c, a ≤ imp b c → a ⊓ b ≤ c
variable {α : Type*} [SemilatticeInf α] [OrderTop α]
def sym (L : Laws α) (a b : α) := L.imp a b ⊓ L.imp b a
/-- Symmetrizing the implication gives another hemiimplicative structure. -/
def symLaws (L : Laws α) : Laws α where
  imp := sym L
  refl := by intro a; simp [sym,L.refl]
  halfAdj := by
    intro a b c h
    exact L.halfAdj a b c (h.trans inf_le_left)
theorem sym_comm (L : Laws α) (a b : α) : (symLaws L).imp a b=(symLaws L).imp b a := by
  change L.imp a b ⊓ L.imp b a = L.imp b a ⊓ L.imp a b
  exact inf_comm (L.imp a b) (L.imp b a)
theorem modusPonens (L : Laws α) (a b : α) : a ⊓ L.imp a b ≤ b := by
  rw [inf_comm]
  exact L.halfAdj _ _ _ le_rfl
theorem implication_top_le (L : Laws α) (a b : α) (h : L.imp a b=⊤) : a≤b := by
  simpa [h] using modusPonens L a b
theorem sym_top_iff (L : Laws α) (a b : α) : sym L a b=⊤ ↔ a=b := by
  constructor
  · intro h
    have hx : ⊤ ≤ L.imp a b := by rw [← h]; exact inf_le_left
    have hy : ⊤ ≤ L.imp b a := by rw [← h]; exact inf_le_right
    exact le_antisymm (implication_top_le L a b (top_le_iff.mp hx))
      (implication_top_le L b a (top_le_iff.mp hy))
  · rintro rfl
    simp [sym,L.refl]
theorem sym_transport (L : Laws α) (a b : α) :
    sym L a b ⊓ a = sym L a b ⊓ b := by
  have hab : sym L a b ⊓ a ≤ b := L.halfAdj _ _ _ inf_le_left
  have hba : sym L a b ⊓ b ≤ a := L.halfAdj _ _ _ inf_le_right
  exact le_antisymm (le_inf inf_le_left hab) (le_inf inf_le_left hba)
def model : Laws Bool where
  imp a b := if a=b then true else false
  refl := by intro a; simp
  halfAdj := by
    intro a b c h
    cases a <;> cases b <;> cases c <;> simp_all
/-- This model is not a fully residuated Heyting implication. -/
theorem model_strict : ((true : Bool) ⊓ false ≤ true) ∧
    ¬ ((true : Bool) ≤ model.imp false true) := by decide
#print axioms symLaws
#print axioms sym_comm
#print axioms sym_top_iff
#print axioms sym_transport
#print axioms model
#print axioms model_strict
end Lean60.Batch12.HemiimplicativeSemilattice
