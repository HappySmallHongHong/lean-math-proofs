import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0201_0250.N0234
def Valid (x y z : ℕ) : Prop :=
  x+y+z=1000 ∧ x+2*y+3*z=2015 ∧ 308<x ∧ 1705<2*y+3*z
theorem solution (x y z : ℕ) : Valid x y z ↔ x=309 ∧ y=367 ∧ z=324 := by
  unfold Valid
  omega
end LeanMathProofs.Range0201_0250.N0234
#print axioms LeanMathProofs.Range0201_0250.N0234.solution
