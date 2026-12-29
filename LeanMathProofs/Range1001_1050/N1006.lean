import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! CEMC 2011 Fryer, Q3(c). Recursion follows the stopping rule on
a natural-number display, with a fixed extra iteration after reaching one digit. -/
namespace LeanMathProofs.Range1001_1050.N1006

def step (n : ℕ) : ℕ := if n < 10 then n else (n / 10) * (n % 10)

def terminal (n : ℕ) : ℕ := step (step (step (step n)))

theorem four_steps_suffice :
    ∀ n : Fin 90, terminal (n.val + 10) < 10 := by decide

theorem classification :
    ∀ n : Fin 90, terminal (n.val + 10) = 4 ↔
      n.val + 10 ∈ ([14,22,27,39,41,72,89,93,98] : List ℕ) := by decide

#print axioms four_steps_suffice
#print axioms classification
end LeanMathProofs.Range1001_1050.N1006
