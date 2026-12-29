import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! CEMC Fryer 2003 Q4(b). Sum each distinct nonempty subset total
from 1,10,...,10^6 once. -/
namespace LeanMathProofs.Range1101_1150.N1122
open Finset

def subsetTotals : Finset ℕ :=
  ((range 7).powerset.image (fun s => ∑ i ∈ s, 10^i)).erase 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem power_sum : ∑ n ∈ subsetTotals, n = 71111104 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem total_count : subsetTotals.card=127 := by decide

#print axioms power_sum
#print axioms total_count
end LeanMathProofs.Range1101_1150.N1122
