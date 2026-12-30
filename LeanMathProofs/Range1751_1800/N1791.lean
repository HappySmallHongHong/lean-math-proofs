import Mathlib
/-! JCMCC129-10, Corollary 6.6 PDF p11: smallest 3-PBIBD(2,3,4;0,2,3),
actual 6-point blocks with pattern (2,1,1), all triple incidences. -/
namespace LeanMathProofs.Range1751_1800.N1791
def blocks : List Nat := [23,27,39,43,29,30,45,46,53,54,57,58]
def group (i : Nat) := i/2
def incid (i j k : Fin 6) : Nat := (blocks.filter fun b => b.testBit i.val && b.testBit j.val && b.testBit k.val).length
theorem block_design : blocks.length = 12 ∧ blocks.Nodup ∧ blocks.all (fun b => ((List.range 6).filter b.testBit).length == 4) = true := by decide
theorem triple_counts (i j k : Fin 6) (h : i<j ∧ j<k) :
    incid i j k = if group i.val ≠ group j.val ∧ group j.val ≠ group k.val then 3 else 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
theorem two_group_example : incid 0 1 2 = 2 ∧ incid 0 2 4 = 3 := by decide
#print axioms LeanMathProofs.Range1751_1800.N1791.block_design
#print axioms LeanMathProofs.Range1751_1800.N1791.triple_counts
#print axioms LeanMathProofs.Range1751_1800.N1791.two_group_example
end LeanMathProofs.Range1751_1800.N1791
