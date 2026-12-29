import Mathlib
namespace LeanMathProofs.Range1401_1450.N1414
open Finset
/-- Boolean input identified with its subset of true coordinates. -/
def majority {n : ℕ} (S : Finset (Fin n)) : Bool := decide (n < 2*S.card)
theorem odd_majority_fixed (n : ℕ) (hn : Odd n) (π : Equiv.Perm (Fin n)) :
    ∃ f : Finset (Fin n) → Bool,
      Monotone f ∧ (∀ S, f Sᶜ = !(f S)) ∧
      ∀ S, f (S.map π.toEmbedding) = f S := by
  refine ⟨majority,?_,?_,?_⟩
  · intro a b hab
    have hc := Finset.card_le_card hab
    unfold majority
    by_cases h1 : n < 2*a.card
    · have h2 : n < 2*b.card := by omega
      simp [h1,h2]
    · simp [h1]
  · intro S
    unfold majority
    have hcard := Finset.card_compl S
    simp only [Fintype.card_fin] at hcard
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    have ⟨k,hk⟩ := hn
    by_cases h1 : n < 2*S.card <;> by_cases h2 : n < 2*Sᶜ.card <;> simp_all <;> omega
  · intro S
    simp [majority]
#print axioms odd_majority_fixed
example : majority ({0,1} : Finset (Fin 3)) = true := by decide
end LeanMathProofs.Range1401_1450.N1414
