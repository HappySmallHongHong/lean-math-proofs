import Mathlib.Data.Finset.Card
/-!
# CIMC 2025 B2(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CIMC.html
The process stops on a 3 or consecutive 2s. A list of exactly ten
entries has a prefix of nine entries from {1,2} with no adjacent 2s.
The tenth entry can be 3 always, or 2 precisely when the prefix ends
with 2. These endings are disjoint. Binary masks of length nine enumerate
each distinct prefix once (1 bit is value 2). No earlier 3 is possible.
-/
namespace LeanMathProofs.Range0301_0350.N0346
def validPrefix (m : ℕ) : Bool :=
  !((List.range 8).any fun i => m.testBit i && m.testBit (i+1))
def prefixes : List ℕ := (List.range 512).filter validPrefix
def endingTwo : List ℕ := prefixes.filter fun m => m.testBit 8
theorem prefix_spec (m : ℕ) : m ∈ prefixes ↔
    m<512 ∧ ∀ i, i<8 → ¬(m.testBit i=true ∧ m.testBit (i+1)=true) := by
  simp [prefixes,validPrefix]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid_prefix_count : prefixes.length=89 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ending_two_count : endingTwo.length=34 := by decide
theorem terminating_count : prefixes.length+endingTwo.length=123 := by
  rw [valid_prefix_count,ending_two_count]
  
#print axioms prefix_spec
#print axioms valid_prefix_count
#print axioms ending_two_count
#print axioms terminating_count
end LeanMathProofs.Range0301_0350.N0346
