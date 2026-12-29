import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0644
open scoped BigOperators

def total : ℕ := ∑ n ∈ (Finset.range 1260).filter (fun n => n%2≠0 ∧ n%3≠0), n

set_option maxRecDepth 20000 in
theorem answer : total=264600 := by decide +kernel

#print axioms answer
end LeanMathProofs.Range0601_0650.N0644
