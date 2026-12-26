import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Local correction: Sababheh, Furuichi and Moradi, JMI 17 (2023) 349–364,
Remark 2.1 p.353 (physical PDF p.5). Correct derivative denominator is the square
of the original denominator, not the square of the weighted arithmetic mean.
https://files.ele-math.com/articles/jmi-17-24.pdf#page=5 -/
namespace Errata.SababhehRadicalDerivative
noncomputable section

def A (x t : ℝ) : ℝ := (1-t)*x+t
def B (x t : ℝ) : ℝ := (1-t)*x^2+t
def f (x t : ℝ) : ℝ := A x t ^ 2 / B x t
def printed (x t : ℝ) : ℝ := (x-1)^2*A x t*((1+x)*t-x)/(A x t)^2
def corrected (x t : ℝ) : ℝ := (x-1)^2*A x t*((1+x)*t-x)/(B x t)^2

theorem derivative (x t : ℝ) (h : B x t ≠ 0) :
    HasDerivAt (f x) (corrected x t) t := by
  have ha : HasDerivAt (A x) (1-x) t := by
    unfold A
    convert (((hasDerivAt_id t).const_sub 1).mul_const x).add (hasDerivAt_id t) using 1; ring
  have hb : HasDerivAt (B x) (1-x^2) t := by
    unfold B
    convert (((hasDerivAt_id t).const_sub 1).mul_const (x^2)).add (hasDerivAt_id t) using 1; ring
  have hh := (ha.pow 2).div hb h
  unfold f corrected
  convert hh using 1
  unfold A B
  ring

theorem counterexample : deriv (f 2) 0 = -(1/4:ℝ) ∧ printed 2 0 = -1 ∧
    deriv (f 2) 0 ≠ printed 2 0 := by
  have h : B 2 0 ≠ 0 := by norm_num [B]
  have hh := (derivative 2 0 h).deriv
  norm_num [corrected,A,B] at hh
  constructor
  · exact hh
  · constructor
    · norm_num [printed,A]
    · rw [hh]; norm_num [printed,A]

theorem signPreservation (x t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (deriv (f x) t ≤ 0 ↔ printed x t ≤ 0) ∧
    (0 ≤ deriv (f x) t ↔ 0 ≤ printed x t) := by
  have ha : 0 < A x t := by
    unfold A
    by_cases h : t=0
    · subst t; simpa using hx
    · have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm h)
      have hm : 0 ≤ (1-t)*x := mul_nonneg (by linarith) hx.le
      linarith
  have hb : 0 < B x t := by
    unfold B
    by_cases h : t=0
    · subst t; simpa using (sq_pos_of_pos hx)
    · have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm h)
      have hm : 0 ≤ (1-t)*x^2 := mul_nonneg (by linarith) (sq_nonneg x)
      linarith
  rw [(derivative x t (ne_of_gt hb)).deriv]
  unfold corrected printed
  simp [div_nonpos_iff, div_nonneg_iff, sq_nonneg, not_le.mpr (sq_pos_of_pos ha), not_le.mpr (sq_pos_of_pos hb)]

#print axioms derivative
#print axioms counterexample
#print axioms signPreservation
end
end Errata.SababhehRadicalDerivative
