import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open Finset
namespace Lean60.Batch07.BMO2017R1Q1
def remainderSum (n : ℕ) := ∑ i ∈ range n, n%(i+1)
-- Exact calculation of all 365 and 366 remainders, using the actual finite sums.
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000
theorem solution : remainderSum 365=remainderSum 366+13 := by decide
#print axioms solution
end Lean60.Batch07.BMO2017R1Q1
