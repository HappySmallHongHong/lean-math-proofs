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
/-! Official HMMT 2026-nov-gutsQ14. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=3
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=8 -/
namespace LeanMathProofs.Range1901_1950.N1905
open BigOperators

theorem cube_injective (x y:ℝ) (h:x^3=y^3):x=y := by
  have e:(x-y)*(x^2+x*y+y^2)=0:=by linear_combination h
  rcases mul_eq_zero.mp e with e|e
  · linarith
  · have hx:0≤x^2:=sq_nonneg x
    have hy:0≤y^2:=sq_nonneg y
    nlinarith [sq_nonneg (x+y)]
theorem answer (a r x y:ℝ) (h1:a*r+a*r^2=20) (h2:a+a*r^3=26) (hx:x^3=a) (hy:y^3=a*r^3) :
 (x+y)^3=86 := by
  have hh:y=r*x:=cube_injective y (r*x) (by rw [hy,mul_pow,hx]; ring)
  rw [hh]
  have e : (x+r*x)^3 = x^3*(1+3*r+3*r^2+r^3) := by ring
  rw [e,hx]
  linear_combination 3*h1+h2

#print axioms cube_injective
#print axioms answer
end LeanMathProofs.Range1901_1950.N1905
