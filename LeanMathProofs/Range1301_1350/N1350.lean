import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1350
/-! UKMT Cayley2025 Q1. Nonzero leading digit a and digit b of a two-digit integer satisfying 10a+b=a+b².
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3 -/
theorem classify (a b : ℕ) (ha : 0<a) (ha' : a<10) (hb : b<10) :
    10*a+b=a+b^2 ↔ a=8 ∧ b=9 := by
  interval_cases b <;> norm_num <;> omega
#print axioms classify
end LeanMathProofs.Range1301_1350.N1350
