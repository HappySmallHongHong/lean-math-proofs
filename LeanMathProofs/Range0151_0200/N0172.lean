import Mathlib.Data.Finset.Card
/-!
# Euclid 2016 Q9(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html
Ten-letter strings over A,B correspond to ten-bit masks 0,...,1023,
leading zeros included; A=false and B=true. An occurrence of ABBA begins
at some index i in 0,...,6. The finite check counts exactly the masks
for which none of these seven tests succeeds. The proof uses kernel decide.
-/
namespace LeanMathProofs.Range0151_0200.N0172
def occurs (m i : ℕ) : Bool :=
  !m.testBit i && m.testBit (i+1) && m.testBit (i+2) && !m.testBit (i+3)
def avoids (m : ℕ) : Bool := !((List.range 7).any (occurs m))
def admissible : List ℕ := (List.range 1024).filter avoids
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count : admissible.length=631 := by decide
#print axioms count
end LeanMathProofs.Range0151_0200.N0172
