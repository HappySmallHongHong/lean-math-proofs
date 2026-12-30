import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Combinatorics Round Q2.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1712

def rolls : List (List ℕ) := (List.range 4).flatMap fun a =>
  (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 4).map fun d => [a,b,c,d]
def score (xs : List ℕ) : ℕ := (xs.eraseDups.map (·+1)).sum
theorem path_count : rolls.length=256 := by decide
theorem total_score : (rolls.map score).sum=1750 := by decide
theorem expected_score : ((rolls.map score).sum : ℚ)/rolls.length=875/128 := by
  rw [total_score,path_count]
  norm_num
#print axioms total_score
#print axioms path_count
#print axioms expected_score

end LeanMathProofs.Range1701_1750.N1712
