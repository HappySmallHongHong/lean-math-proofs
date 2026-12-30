import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Guts Round Q22.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=5
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=14
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1724

theorem solve (a b c : ℂ) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : a^3-4*a^2+5*b*c=67) (h2 : b^3-4*b^2+5*a*c=67)
    (h3 : c^3-4*c^2+5*a*b=67) : a*b*c=42 := by
  have e1 : (a-b)*(a^2+a*b+b^2-4*(a+b)-5*c)=0 := by linear_combination h1-h2
  have e2 : (a-c)*(a^2+a*c+c^2-4*(a+c)-5*b)=0 := by linear_combination h1-h3
  have e3 : (b-c)*(b^2+b*c+c^2-4*(b+c)-5*a)=0 := by linear_combination h2-h3
  have d1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hab)
  have d2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hac)
  have d3 := (mul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr hbc)
  have e4 : (b-c)*(a+b+c+1)=0 := by linear_combination d1-d2
  have hs := (mul_eq_zero.mp e4).resolve_left (sub_ne_zero.mpr hbc)
  have hp : a*b+b*c+c*a=5 := by
    linear_combination -(d1+d2+d3-2*(a+b+c-1)*hs+13*hs)/3
  linear_combination (h1+h2+h3-( (a+b+c)^2-(a+b+c)+1 - 3*(a*b+b*c+c*a) - 4*(a+b+c-1))*hs+
    -16*hp)/3
#print axioms solve

end LeanMathProofs.Range1701_1750.N1724
