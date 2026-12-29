import Mathlib.Data.Finset.Card
/-!
# Euclid 2024 Q9(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html
The nine steps are represented by nine bits (1=right, 0=left).
Endpoint 3 means exactly six right steps. Count changes between successive
bits; the sequence is counted iff this number is even. Integers in
[0,512) correspond bijectively to nine-bit sequences, leading zeros included.
-/
namespace LeanMathProofs.Range0101_0150.N0113
def rightCount (m : ℕ) : ℕ :=
  ((List.range 9).filter (fun i => m.testBit i)).length
def changes (m : ℕ) : ℕ :=
  ((List.range 8).filter (fun i => m.testBit i != m.testBit (i+1))).length
def admissible (m : ℕ) : Bool := decide (rightCount m=6 ∧ changes m % 2=0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem even_change_count : ((List.range 512).filter admissible).length=42 := by decide
#print axioms even_change_count
end LeanMathProofs.Range0101_0150.N0113
