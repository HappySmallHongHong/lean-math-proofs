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
/-! Official HMMT 2026-nov-gutsQ25. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=5
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=18 -/
namespace LeanMathProofs.Range1901_1950.N1910
open BigOperators
def P (a b c d e f g x:ℝ):ℝ := a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6
theorem answer (a b c d e f g:ℝ)
 (h2:P a b c d e f g 2=(3:ℝ)/2)
 (h3:P a b c d e f g 3=(11:ℝ)/6)
 (h4:P a b c d e f g 4=(25:ℝ)/12)
 (h5:P a b c d e f g 5=(137:ℝ)/60)
 (h6:P a b c d e f g 6=(49:ℝ)/20)
 (h7:P a b c d e f g 7=(363:ℝ)/140)
 (h8:P a b c d e f g 8=(761:ℝ)/280)
 : P a b c d e f g 0=15/56 := by
  unfold P at *
  linear_combination ((28:ℝ)/1)*h2+((-112:ℝ)/1)*h3+((210:ℝ)/1)*h4+((-224:ℝ)/1)*h5+((140:ℝ)/1)*h6+((-48:ℝ)/1)*h7+((7:ℝ)/1)*h8

#print axioms answer
end LeanMathProofs.Range1901_1950.N1910
