import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Theme Round Q4.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/solutions.pdf#page=2
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1716

theorem unique_digits (e a r t h : ℕ) (he : 0<e) (hh : 0<h)
    (eb : e<10) (ab : a<10) (rb : r<10) (tb : t<10) (hb : h<10)
    (eqn : (10000*h+1000*a+100*t+10*e+r)+(10000*h+1000*e+100*a+10*r+t)=
      10000*e+1000*a+100*r+10*t+h) :
    e=9 ∧ a=9 ∧ r=7 ∧ t=7 ∧ h=4 := by
  interval_cases e <;> interval_cases h <;> try omega
  all_goals interval_cases t <;> omega
theorem witness :
    (10000*4+1000*9+100*7+10*9+7)+(10000*4+1000*9+100*9+10*7+7)=99774 := by decide
#print axioms unique_digits
#print axioms witness

end LeanMathProofs.Range1701_1750.N1716
