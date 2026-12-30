import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2023-nov-gutsQ12.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/problems.pdf#page=2
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/solutions.pdf#page=6
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1836
open BigOperators

theorem answer (a b c:ℚ) (h:a+b+c=97) (hwo:(a*(a-1)+b*(b-1)+c*(c-1))/(97*96)=5/12) : (a^2+b^2+c^2)/97^2=41/97 := by
  have he : a*(a-1)+b*(b-1)+c*(c-1)=3880 := by linear_combination (97*96:ℚ)*hwo
  linear_combination (he+h)/(97^2:ℚ)
#print axioms answer

end LeanMathProofs.Range1801_1850.N1836
