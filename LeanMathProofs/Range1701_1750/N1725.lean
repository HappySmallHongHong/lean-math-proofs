import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Guts Round Q23.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=5
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=15
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1725

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun l=>[false::l,true::l]
def firstCount : List Bool → Bool → ℕ
  | [], _ => 0
  | s::ss, first => (if first then 1 else 0) + firstCount ss (if s then !first else first)
def valid (xs : List Bool) : Bool := (xs.filter id).length==6
def paths := (words 12).filter valid
theorem paths_count : paths.length=924 := by decide
theorem total_turns : (paths.map fun xs=>firstCount xs true).sum=5940 := by decide
theorem answer : ((paths.map fun xs=>firstCount xs true).sum : ℚ)/paths.length=45/7 := by
  rw [paths_count,total_turns]
  norm_num
#print axioms paths_count
#print axioms total_turns
#print axioms answer
end LeanMathProofs.Range1701_1750.N1725
