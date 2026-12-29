import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0697
structure Consistent (α : Type*) [PartialOrder α] [OrderBot α] [OrderTop α] where
  inv : α → α
  invol : ∀ x, inv (inv x)=x
  anti : Antitone inv
  same_cone : ∀ x y, x≠⊥ → x≠⊤ → y≠⊥ → y≠⊤ →
    ∀ z, (z≤x ∧ z≤ inv x) ↔ (z≤y ∧ z≤ inv y)
  directed_nonzero : ∀ x y : α, x≠⊥ → y≠⊥ → ∃ z, z≠⊥ ∧ z≤x ∧ z≤y

variable {α : Type*} [PartialOrder α] [OrderBot α] [OrderTop α]
theorem inv_bot (P : Consistent α) : P.inv ⊥ = ⊤ := by
  apply top_unique
  have h := P.anti (bot_le : ⊥ ≤ P.inv ⊤)
  simpa [P.invol] using h
theorem inv_top (P : Consistent α) : P.inv ⊤=⊥ := by
  rw [← inv_bot P,P.invol]
theorem least_nonzero (P : Consistent α) (x : α) (hx : x≠⊥) (ht : x≠⊤) :
    ∃! a : α, a≠⊥ ∧ ∀ y, y≠⊥ → a≤y := by
  have hix : P.inv x≠⊥ := by
    intro h; apply ht
    rw [← P.invol x,h,inv_bot P]
  obtain ⟨a,ha,hax,hai⟩ := P.directed_nonzero x (P.inv x) hx hix
  have hm : ∀ y, y≠⊥ → a≤y := by
    intro y hy
    by_cases hyt : y=⊤
    · rw [hyt]; exact le_top
    · exact ((P.same_cone x y hx ht hy hyt a).mp ⟨hax,hai⟩).1
  refine ⟨a,⟨ha,hm⟩,?_⟩
  intro b hb
  exact le_antisymm (hb.2 a ha) (hm b hb.1)

def model : Consistent (Fin 4) where
  inv := Fin.rev
  invol := by decide +kernel
  anti := by unfold Antitone; decide +kernel
  same_cone := by decide +kernel
  directed_nonzero := by decide +kernel
theorem model_nontrivial : (1:Fin 4)≠⊥ ∧ (1:Fin 4)≠⊤ := by decide
#print axioms inv_bot
#print axioms inv_top
#print axioms least_nonzero
#print axioms model
#print axioms model_nontrivial
end LeanMathProofs.Range0651_0700.N0697
