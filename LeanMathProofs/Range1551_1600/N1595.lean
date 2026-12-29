import Mathlib

namespace LeanMathProofs.Range1551_1600.N1595

/-- For fixed four distinct values 8,11,16,17, the third ordered value
after inserting the distinct integer x is this piecewise median. -/
def median (x : ℤ) : ℤ := if x<11 then 11 else if x<16 then x else 16

theorem possibilities (x : ℤ) :
    (x≠8 ∧ x≠11 ∧ x≠16 ∧ x≠17 ∧ x+16+8+17+11=5*median x) ↔
    (x=3 ∨ x=13 ∨ x=28) := by
  unfold median
  split_ifs <;> omega

theorem sum_possible : (3:ℤ)+13+28=44 := by decide

#print axioms possibilities
#print axioms sum_possible

end LeanMathProofs.Range1551_1600.N1595
