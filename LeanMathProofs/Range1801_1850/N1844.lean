import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-feb-combQ3.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/comb/solutions.pdf#page=1
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1844
open BigOperators

-- A membership mask specifies the six labels 1,2,3,5,6,7 to the left of 4.
def wrong (m:ℕ) : ℕ :=
 ((List.range 3).filter fun i=>!m.testBit i).length +
 ((List.range 3).filter fun i=>m.testBit (i+3)).length
def leftSize (m:ℕ) : ℕ := ((List.range 6).filter fun i=>m.testBit i).length
def weight (m:ℕ) : ℕ := Nat.factorial (leftSize m)*Nat.factorial (6-leftSize m)
def allowed : List ℕ := (List.range 64).filter fun m=>decide (wrong m≤1)
theorem masks_exact : allowed=[3,5,6,7,15,23,39] := by decide
theorem answer : (allowed.map weight).sum=324 := by rw [masks_exact]; decide
theorem crossing_cost (x:ℕ) (hx:x≠4) : (if 4<x then 1 else 0)+(if x<4 then 1 else 0)=1 := by split_ifs <;> omega
#print axioms masks_exact
#print axioms answer
#print axioms crossing_cost
end LeanMathProofs.Range1801_1850.N1844
