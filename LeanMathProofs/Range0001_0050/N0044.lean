import Mathlib.Data.List.Permutation
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0001_0050.N0044
-- 0 = left sock, 1 = right sock, 2 = pants, 3 = left shoe, 4 = right shoe, 5 = shirt.
def orders : List (List ℕ) := [0,1,2,3,4,5].permutations'
def valid (l : List ℕ) : Bool :=
  decide (l.idxOf 0 < l.idxOf 3 ∧ l.idxOf 1 < l.idxOf 4 ∧
          l.idxOf 2 < l.idxOf 3 ∧ l.idxOf 2 < l.idxOf 4)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem solution : (orders.filter valid).length = 96 := by decide +kernel
end LeanMathProofs.Range0001_0050.N0044
#print axioms LeanMathProofs.Range0001_0050.N0044.solution
