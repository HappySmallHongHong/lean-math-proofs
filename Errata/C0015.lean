import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace LeanMathProofs.Corrections.C0015
-- In the original right triangle, c=AB, a=BC and b=CA.
-- P,Q are on AB and BP=BC=a, AQ=AC=b.
-- The distances along the line are AP=c-a, BQ=c-b.
theorem corrected (a b c : ℝ) (h : c^2=a^2+b^2) :
    2*(c-a)*(c-b)=(a+b-c)^2 := by
  linear_combination h
theorem counterexample :
    (5:ℝ)^2=3^2+4^2 ∧ (3:ℝ)+4-2*5 ≠ (3:ℝ)+4-5 ∧
    2*((5:ℝ)-3)*(5-4) ≠ (3+4-2*5)^2 ∧
    2*((5:ℝ)-3)*(5-4) = (3+4-5)^2 := by norm_num
end LeanMathProofs.Corrections.C0015
#print axioms LeanMathProofs.Corrections.C0015.corrected
#print axioms LeanMathProofs.Corrections.C0015.counterexample
