import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Euclid 2024, Q5(b): maximizing the gap between x-intercepts

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html

The two real, distinct x-intercepts of the stated parabola are ordered
x < y; their distance is y-x. We prove the universal bound and equality
condition and exhibit intercepts at the maximizer, rather than merely
simplifying the discriminant.
-/
namespace LeanMathProofs.Range0001_0050.N0013

def rootOf (t x : ℝ) : Prop := x^2 - 4*t*x + 5*t^2 - 6*t = 0

theorem max_gap (t x y : ℝ) (hxy : x < y)
    (hx : rootOf t x) (hy : rootOf t y) :
    y-x ≤ 6 ∧ (y-x=6 ↔ t=3) := by
  unfold rootOf at hx hy
  have hf : (x-y)*(x+y-4*t)=0 := by linear_combination hx-hy
  have hs := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr (ne_of_lt hxy))
  have hyval : y=4*t-x := by linarith
  have hidentity : (y-x)^2 + 4*(t-3)^2=36 := by
    rw [hyval]
    linear_combination 4*hx
  have hbound : y-x ≤ 6 := by
    by_contra! h
    have hprod : 0 < (y-x-6)*(y-x+6) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (t-3)]
  refine ⟨hbound, ?_⟩
  constructor
  · intro h
    rw [h] at hidentity
    have hzero : (t-3)^2 = 0 := by linarith
    have hfac : (t-3)*(t-3)=0 := by simpa only [pow_two] using hzero
    rcases mul_eq_zero.mp hfac with hh | hh <;> linarith
  · intro h
    rw [h] at hidentity
    have hfac : (y-x-6)*(y-x+6)=0 := by nlinarith
    have hh := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt (by linarith))
    linarith

theorem max_gap_attained : ∃ x y : ℝ, x < y ∧ rootOf 3 x ∧ rootOf 3 y ∧ y-x=6 := by
  refine ⟨3,9,?_,?_,?_,?_⟩ <;> norm_num [rootOf]

#print axioms max_gap
#print axioms max_gap_attained
end LeanMathProofs.Range0001_0050.N0013
