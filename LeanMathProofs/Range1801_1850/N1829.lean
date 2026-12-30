import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-nov-thmQ4.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/solutions.pdf#page=2
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1829
open BigOperators

def values : List ℕ := (List.range 4).flatMap fun i => (List.range 4).flatMap fun t => (List.range 4).map fun e => ((i+1)*(t+1)*(e+1))/5
theorem answer : values.sum=168 := by decide
#print axioms answer

end LeanMathProofs.Range1801_1850.N1829
