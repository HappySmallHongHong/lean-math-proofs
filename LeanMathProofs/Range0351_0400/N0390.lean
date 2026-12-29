import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0390
def works (p : ℕ) := p.Prime ∧ p<100 ∧ p∣3^32-2^32
theorem solution :
    ∃ p q r s : ℕ, p<q ∧ q<r ∧ r<s ∧ works p ∧ works q ∧ works r ∧ works s := by
  refine ⟨5,13,17,97,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> unfold works <;> decide
#print axioms solution
end LeanMathProofs.Range0351_0400.N0390
