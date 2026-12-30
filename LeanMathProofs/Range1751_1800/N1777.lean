import Mathlib

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q11.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1777
open BigOperators

def good (a b c d:ℕ) : Bool := decide (0<a ∧ a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  max (max a b) (max c d)=min (min a b) (min c d)+3 ∧ (a=b+1 ∨ b=a+1 ∨ b=c+1 ∨ c=b+1 ∨ c=d+1 ∨ d=c+1))
def subtotal (a:ℕ) : ℕ := ((List.range 10).flatMap fun b => (List.range 10).flatMap fun c => (List.range 10).filter fun d=>good a b c d).length
theorem count : ((List.range 10).map subtotal).sum=148 := by decide
#print axioms count

end LeanMathProofs.Range1751_1800.N1777
