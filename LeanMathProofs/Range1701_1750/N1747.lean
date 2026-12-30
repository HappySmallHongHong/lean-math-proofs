import Mathlib

/- KPSSCenteredThree — Kwiatkowski Phillips Schmidt Shin 1992, printed pp163–165, Eq(5),(10),(11),(13), Bartlett lag1
Centered triple e=(a,b,-a-b), cutoff1; exact finite KPSS score 1/3 for every nonzero triple, variance positivity and nonzero autocovariance witness. No asymptotic null inference.
https://doi.org/10.1016/0304-4076(92)90104-Y -/

namespace LeanMathProofs.Range1701_1750.N1747
noncomputable section
-- KPSS (1992), (5), (10), (11), (13): T=3, lag cutoff 1,
-- Bartlett weight 1/2, centered residuals e3=-(a+b).
def partialNumerator (a b : ℝ) := (a^2+(a+b)^2)/9
def longVariance (a b : ℝ) := (a^2+b^2+(-a-b)^2+2*(1/2:ℝ)*(a*b+b*(-a-b)))/3
def score (a b : ℝ) := partialNumerator a b / longVariance a b
theorem denominator_identity (a b : ℝ) : longVariance a b=(a^2+(a+b)^2)/3 := by
  unfold longVariance
  ring
theorem positive_variance (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < longVariance a b := by
  rw [denominator_identity]
  rcases h with ha|hb
  · have hp : 0 < a^2 := sq_pos_of_ne_zero ha
    positivity
  · by_cases ha : a=0
    · subst a; simpa using (show 0 < b^2/3 by positivity)
    · have hp : 0 < a^2 := sq_pos_of_ne_zero ha
      positivity
theorem centered_lag_one_degeneracy (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : score a b=1/3 := by
  have hp := positive_variance a b h
  rw [denominator_identity] at hp
  have hn : a^2+(a+b)^2 ≠ 0 := by intro hn; rw [hn] at hp; norm_num at hp
  unfold score partialNumerator
  rw [denominator_identity]
  field_simp
  ring
theorem witness : score 1 1=1/3 ∧ 1*(1:ℝ)+1*(-1-1) ≠ 0 := by norm_num [score,partialNumerator,longVariance]
#print axioms denominator_identity
#print axioms positive_variance
#print axioms centered_lag_one_degeneracy
#print axioms witness
end
end LeanMathProofs.Range1701_1750.N1747
