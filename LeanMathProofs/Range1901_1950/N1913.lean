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
/-! Official HMMT 2026-nov-gutsQ33. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=6
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=25 -/
namespace LeanMathProofs.Range1901_1950.N1913
open BigOperators

def next (r:ℕ):ℕ := (10*r)%179
def digit (r:ℕ):ℕ := (10*r)/179
def orbit : ℕ→ℕ
| 0=>1
| n+1=>next (orbit n)
theorem orbit_mod (n:ℕ):orbit n=10^n%179 := by
  induction n with
  | zero => decide
  | succ n ih => rw [orbit,next,ih,pow_succ,Nat.mul_comm (10^n) 10,Nat.mul_mod]; simp
def squareSum : ℕ→ℕ→ℕ
| 0,_=>0
| n+1,r=>digit r^2+squareSum n (next r)
theorem exact_sum : squareSum 178 1=5049 := by decide
theorem period : orbit 178=1 := by decide
theorem digits_valid (r:ℕ) (hr:r<179):digit r<10∧r*10=179*digit r+next r := by unfold digit next; omega
theorem distinct_remainders : (List.range 178 |>.map orbit).Nodup := by decide

#print axioms orbit_mod
#print axioms exact_sum
#print axioms period
#print axioms digits_valid
#print axioms distinct_remainders
end LeanMathProofs.Range1901_1950.N1913
