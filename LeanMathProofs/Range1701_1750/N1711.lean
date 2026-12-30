import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Combinatorics Round Q1.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1711

def topics : List (List ℕ) := (List.range 4).flatMap fun a =>
  (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 4).map fun d => [a,b,c,d]
def good (xs : List ℕ) : Bool := xs.contains 0 && xs.contains 1 && xs.contains 2
def allTopics (xs : List ℕ) : Bool := good xs && xs.contains 3
theorem total : topics.length=256 := by decide
theorem condition_nonempty : (topics.filter good).length=60 := by decide
theorem numerator : (topics.filter allTopics).length=24 := by decide
theorem conditional_probability :
    ((topics.filter allTopics).length : ℚ) / (topics.filter good).length = 2/5 := by
  rw [numerator,condition_nonempty]
  norm_num
#print axioms total
#print axioms conditional_probability
#print axioms condition_nonempty
#print axioms numerator

end LeanMathProofs.Range1701_1750.N1711
