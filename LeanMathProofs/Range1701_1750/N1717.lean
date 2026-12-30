import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Theme Round Q5.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/solutions.pdf#page=2
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1717

-- Each index records the copy of the three-letter block, preserving actual order.
def selections : List (ℕ × ℕ × ℕ × ℕ) := (List.range 10).flatMap fun a =>
  (List.range 10).flatMap fun b => (List.range 10).flatMap fun c =>
    (List.range 10).map fun d => (a,b,c,d)
def valid (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 < p.2.2.2)
theorem block_order_iff (a b c d : ℕ) :
    (3*a < 3*b+1 ∧ 3*b+1 < 3*c+2 ∧ 3*c+2 < 3*d) ↔
      a≤b ∧ b≤c ∧ c<d := by omega
theorem count : (selections.filter valid).length=495 := by decide
#print axioms block_order_iff
#print axioms count

end LeanMathProofs.Range1701_1750.N1717
