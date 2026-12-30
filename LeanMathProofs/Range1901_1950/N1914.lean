import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-thmQ2. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/solutions.pdf#page=2 -/
namespace LeanMathProofs.Range1901_1950.N1914
open BigOperators

theorem lower (x y:ℕ) (hpos:0<102*x+103*y) (h:100∣102*x+103*y) : 3500≤102*x+103*y := by
  have hm:=Nat.mod_eq_zero_of_dvd h
  omega
theorem witness : 102*2+103*32=3500 ∧ 100∣(102*2+103*32:ℕ) := by decide

#print axioms lower
#print axioms witness
end LeanMathProofs.Range1901_1950.N1914
