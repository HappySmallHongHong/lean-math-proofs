import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q20.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=4
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=10
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1782
open BigOperators

noncomputable def p (x:ℝ):ℝ := x^4-20*x^3+24*x^2-20*x+25
noncomputable def dp (x:ℝ):ℝ := 4*x^3-60*x^2+48*x-20
theorem tangency (x y m c:ℝ) (hne:x≠y) (h1:p x=m*x+c) (h2:p y=m*y+c) (h3:dp x=m) (h4:dp y=m) : x*y= -38 := by
  have A:(x-y)*(4*(x^2+x*y+y^2)-60*(x+y)+48)=0 := by unfold dp at h3 h4; linear_combination h3-h4
  have a:4*(x^2+x*y+y^2)-60*(x+y)+48=0 := (mul_eq_zero.mp A).resolve_left (sub_ne_zero.mpr hne)
  have B:(x-y)^2*(x^2+2*x*y+3*y^2-20*(x+2*y)+24)=0 := by unfold p at h1 h2; unfold dp at h4; linear_combination h1-h2-(x-y)*h4
  have b:x^2+2*x*y+3*y^2-20*(x+2*y)+24=0 := (mul_eq_zero.mp B).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))
  have C:(y-x)^2*(y^2+2*x*y+3*x^2-20*(y+2*x)+24)=0 := by unfold p at h1 h2; unfold dp at h3; linear_combination h2-h1-(y-x)*h3
  have c':y^2+2*x*y+3*x^2-20*(y+2*x)+24=0 := (mul_eq_zero.mp C).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))
  have E:(x-y)*(2*(x+y)-20)=0 := by linear_combination c'-b
  have e:2*(x+y)-20=0 := (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr hne)
  nlinarith only [a,e, (by linear_combination (x+y+10)*e : 2*(x+y)^2-200=0)]
#print axioms tangency

end LeanMathProofs.Range1751_1800.N1782
