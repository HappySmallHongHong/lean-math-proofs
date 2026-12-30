import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Guts Round Q1.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1718

theorem unique_digits (h m t : ℕ) (hpos : 0<h) (hb : h<10) (mb : m<10) (tb : t<10)
    (he : 1000*h+110*m+t = (100*h+10*t+m)*(10*h+t)) :
    h=1 ∧ m=0 ∧ t=0 := by
  have h1 : h=1 := by
    by_contra hne
    have h2 : 2≤h := by omega
    nlinarith [Nat.zero_le (m*t),Nat.zero_le (h*m),Nat.zero_le (h*t),Nat.zero_le (t*t), Nat.mul_le_mul_left h h2]
  subst h
  have ht : t≤4 := by nlinarith [Nat.zero_le (t*t),Nat.zero_le (m*t)]
  interval_cases t <;> omega
theorem witness : 1000=100*10 := by decide
#print axioms unique_digits
#print axioms witness

end LeanMathProofs.Range1701_1750.N1718
