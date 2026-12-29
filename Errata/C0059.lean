import Mathlib.Tactic
/-! Mathematics Competitions 30(1) (2017), Andy Liu, Spring2017 Problem3,
Ryan Morrill solution, printed p62, PDF p67.
https://www.wfnmc.org/Journal%202017%201.pdf#page=67
The first displayed difference has its left-hand side reversed.
-/
namespace LeanMathProofs.Corrections.C0059
def a (k:ℕ) : ℚ := (1/2)^k+(65/64)^k
theorem sign_correction :
    a 4-a 5=1/32-(1/64)*(65/64:ℚ)^4 ∧
    a 5-a 4=(1/64)*(65/64:ℚ)^4-1/32 ∧ a 4-a 5>0 ∧ a 5-a 4<0 := by
  norm_num [a]
theorem printed_equality_false :
    a 4-a 5≠(1/64)*(65/64:ℚ)^4-1/32 := by norm_num [a]
theorem second_inequality_correct : a 6-a 5=(1/64)*(65/64:ℚ)^5-1/64 ∧ 0<a 6-a 5 := by
  norm_num [a]
#print axioms sign_correction
#print axioms printed_equality_false
#print axioms second_inequality_correct
end LeanMathProofs.Corrections.C0059
