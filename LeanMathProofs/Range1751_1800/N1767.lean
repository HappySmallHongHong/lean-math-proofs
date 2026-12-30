import Mathlib

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q3.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=1
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1767
open BigOperators

def success (a b c : Fin 6) : Bool := decide (
  (a=b ∧ ((a.val+1)+(b.val+1)+(c.val+1))%2=0) ∨
  (a≠b ∧ ((a.val+1)+(b.val+1))%2=0))
def good : List (Fin 6 × Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
    (List.finRange 6).filterMap fun c => if success a b c then some (a,b,c) else none
theorem count_good : good.length=90 := by decide
theorem probability : (good.length : ℚ)/216=5/12 := by rw [count_good]; norm_num
#print axioms count_good
#print axioms probability

end LeanMathProofs.Range1751_1800.N1767
