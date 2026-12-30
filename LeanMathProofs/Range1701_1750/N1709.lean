import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Algebra and Number Theory Round Q4.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/solutions.pdf#page=2
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1709

theorem solve (a b c : ℂ) (hbc : b≠c)
    (h1 : a^2+a*b+b^2=3*(a+b))
    (h2 : a^2+a*c+c^2=3*(a+c))
    (h3 : b^2+b*c+c^2=5*(b+c)+1) : a=7/2 := by
  have h : (b-c)*(a+b+c-3)=0 := by linear_combination h1-h2
  have hs : a+b+c=3 := by
    rcases mul_eq_zero.mp h with hc|hc
    · exact False.elim (hbc (sub_eq_zero.mp hc))
    · linear_combination hc
  have hh : (b-c)*(b^2+b*c+c^2-3*(b+c))=0 := by
    linear_combination (b-a)*h1 - (c-a)*h2
  have hb : b^2+b*c+c^2=3*(b+c) := by
    rcases mul_eq_zero.mp hh with h0|h0
    · exact False.elim (hbc (sub_eq_zero.mp h0))
    · linear_combination h0
  linear_combination hs+(h3-hb)/2
#print axioms solve

end LeanMathProofs.Range1701_1750.N1709
