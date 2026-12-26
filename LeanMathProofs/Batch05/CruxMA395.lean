import Mathlib.Tactic.NormNum
namespace CruxMA395
def Valid (x y z : ℕ) : Prop :=
  x+y+z=1000 ∧ x+2*y+3*z=2015 ∧ 308<x ∧ 1705<2*y+3*z
theorem solution (x y z : ℕ) : Valid x y z ↔ x=309 ∧ y=367 ∧ z=324 := by
  unfold Valid
  omega
end CruxMA395
#print axioms CruxMA395.solution
