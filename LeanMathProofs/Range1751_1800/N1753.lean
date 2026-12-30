import Mathlib

/- FlemingHarringtonCrossing — SAS/STAT LIFETEST Table77.3 and Unstratified Tests, product-limit previous event weights and score/variance; Harrington Fleming 1982 original DOI
Two-event weighted deviation/variance; swapped groups negate score and preserve variance; crossing example unweighted zero but previous pooled survival weight7/8 nonzero 1/16, variance113/256. Conditional fictional event counts, no clinical inference.
https://documentation.sas.com/api/docsets/statug/v_035/content/lifetest.pdf?locale=en -/

namespace LeanMathProofs.Range1751_1800.N1753
noncomputable section
-- Two unfixed event times, real risk counts interpreted as positive counts.
-- Finite two-group weighted rank-score and variance terms.
def deviation (a b d x : ℝ) := x-a*d/(a+b)
def variance (a b d : ℝ) := a*b*d*(a+b-d)/((a+b)^2*(a+b-1))
def score (a b d x u v e y w : ℝ) := deviation a b d x+w*deviation u v e y
def varScore (a b d u v e w : ℝ) := variance a b d+w^2*variance u v e
theorem swapped_deviation (a b d x : ℝ) (h : a+b≠0) :
 deviation b a d (d-x) = -deviation a b d x := by
 unfold deviation
 rw [add_comm b a]
 field_simp
 ring
theorem swapped_variance (a b d : ℝ) : variance b a d=variance a b d := by
 unfold variance; rw [add_comm b a,mul_comm b a]
theorem weighted_group_swap (a b d x u v e y w : ℝ) (h : a+b≠0) (h' : u+v≠0) :
 score b a d (d-x) v u e (e-y) w= -score a b d x u v e y w ∧
 varScore b a d v u e w=varScore a b d u v e w := by
 unfold score varScore
 rw [swapped_deviation a b d x h,swapped_deviation u v e y h',
   swapped_variance b a d,swapped_variance v u e]
 constructor <;> ring
-- Start at (4,4), group A has one event; one B observation is censored
-- before time 2 so risk counts (3,3), event in B. Pooled KM before time2 =7/8.
theorem crossing_witness :
 score 4 4 1 1 3 3 1 0 1=0 ∧
 score 4 4 1 1 3 3 1 0 (1-1/(4+4))=1/16 ∧
 varScore 4 4 1 3 3 1 (1-1/(4+4))=113/256 := by
 norm_num [score,deviation,varScore,variance]
#print axioms swapped_deviation
#print axioms swapped_variance
#print axioms weighted_group_swap
#print axioms crossing_witness
end
end LeanMathProofs.Range1751_1800.N1753
