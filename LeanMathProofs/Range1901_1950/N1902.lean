import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-gutsQ7. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=2
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=3 -/
namespace LeanMathProofs.Range1901_1950.N1902
open BigOperators

def P (a b c x:ℝ):ℝ := a*x^2+b*x+c
theorem answer (a b c:ℝ) (h1:P a b c 10-P a b c 1-P a b c 9=62) (h2:P a b c 10-P a b c 2-P a b c 8=118) :
 P a b c 10-P a b c 3-P a b c 7=158 := by
  unfold P at *
  linear_combination (-5/7:ℝ)*h1+(12/7:ℝ)*h2

#print axioms answer
end LeanMathProofs.Range1901_1950.N1902
