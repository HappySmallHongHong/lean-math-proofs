import Mathlib.Tactic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Guts Round Q2.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1719

-- Clockwise four corner colors, and unique missing mid-edge color.
def corners : List (ℕ × ℕ × ℕ × ℕ) := (List.range 3).flatMap fun a =>
  (List.range 3).flatMap fun b => (List.range 3).flatMap fun c =>
    (List.range 3).map fun d => (a,b,c,d)
def valid (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (p.1≠p.2.1 ∧ p.2.1≠p.2.2.1 ∧ p.2.2.1≠p.2.2.2 ∧ p.2.2.2≠p.1)
theorem missing (x y : ℕ) (hx:x<3) (hy:y<3) (hne:x≠y) :
    ∃! z : ℕ, z<3 ∧ z≠x ∧ z≠y := by
  refine ⟨3-x-y,?_,?_⟩
  · omega
  · intro z hz
    omega
theorem count : (corners.filter valid).length=18 := by decide
#print axioms missing
#print axioms count
end LeanMathProofs.Range1701_1750.N1719
