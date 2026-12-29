import Mathlib

namespace LeanMathProofs.Range1501_1550.N1534

/-- Recurrence gives the sixth term 3a+5b; classify the positive initial pairs. -/
def dunbar (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | k+2 => dunbar a b k + dunbar a b (k+1)

theorem sixth_formula (a b : ℕ) : dunbar a b 5 = 3*a+5*b := by
  simp [dunbar]
  ring

theorem sixth (a b : ℕ) (ha : 0<a) (hab : a<b) :
    3*a+5*b=104 ↔ (a=3 ∧ b=19) ∨ (a=8 ∧ b=16) := by omega
#print axioms sixth

#print axioms sixth_formula

end LeanMathProofs.Range1501_1550.N1534
