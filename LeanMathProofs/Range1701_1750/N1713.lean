import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Combinatorics Round Q4.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/solutions.pdf#page=2
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1713

def expected : ℕ → ℚ
  | 0 => 1
  | n+1 => (1 - 1/(2*(↑(n+1) : ℚ)))*expected n
theorem conditional_mean (n : ℕ) (x : ℚ) :
    (1/(↑(n+1) : ℚ))*(x/2) + (1-1/(↑(n+1) : ℚ))*x =
      (1-1/(2*(↑(n+1) : ℚ)))*x := by
  have hn : (↑(n+1) : ℚ)≠0 := by positivity
  field_simp
  ring
theorem answer : expected 5=63/256 := by norm_num [expected]
#print axioms conditional_mean
#print axioms answer

end LeanMathProofs.Range1701_1750.N1713
