import Mathlib

namespace LeanMathProofs.Range1501_1550.N1524

/-- Digits of a three-digit integer and of the result of deleting its middle digit. -/
theorem middle_digit (a b c : ℕ) (ha : 1 ≤ a) (ha' : a < 10)
    (hb : b < 10) (hc : c < 10) :
    100*a+10*b+c = 13*(10*a+c) ↔
    (a=1 ∧ b=3 ∧ c=0) ∨ (a=1 ∧ b=9 ∧ c=5) ∨
    (a=2 ∧ b=6 ∧ c=0) ∨ (a=3 ∧ b=9 ∧ c=0) := by
  omega

#print axioms middle_digit

end LeanMathProofs.Range1501_1550.N1524
