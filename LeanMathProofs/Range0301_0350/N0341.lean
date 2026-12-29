import Mathlib.Data.Finset.Card
/-!
# CIMC 2024 A5
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html
Rows begin (5,r), r=5,...,99, and the five remaining columns sum
the previous two. Thus row r is the seven affine values below.
Each list count is its number of cells equal to a fixed two-digit n;
summing the 95 counts preserves all multiplicities. The final filter
tests exactly two-digit integers occurring in precisely five cells.
-/
namespace LeanMathProofs.Range0301_0350.N0341
def row (r : ℕ) : List ℕ := [5,r,r+5,2*r+5,3*r+10,5*r+15,8*r+25]
def frequency (n : ℕ) : ℕ :=
  (((List.range 95).map fun i => (row (i+5)).count n)).sum
def qualifying : List ℕ := (List.range 100).filter fun n => decide (10≤n ∧ frequency n=5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_values : qualifying=[55,65,73,85,97] := by decide
theorem count : qualifying.length=5 := by rw [exact_values]; decide
#print axioms exact_values
#print axioms count
end LeanMathProofs.Range0301_0350.N0341
