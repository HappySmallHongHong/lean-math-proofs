import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1432

def lambda2 (D a b c : ℝ) := (2*(a+b+c)+Real.sqrt (3*(a^2+b^2+c^2)))/D
def lambda3 (D a b c : ℝ) := 3*(a+b+c)/D

 theorem lambda2_ge_lambda3 (D a b c : ℝ) (hD : 0 < D) : lambda3 D a b c ≤ lambda2 D a b c := by
  have hS : 0 ≤ 3*(a^2+b^2+c^2) := by positivity
  have hs := Real.sq_sqrt hS
  have hs0 := Real.sqrt_nonneg (3*(a^2+b^2+c^2))
  have hle : a+b+c ≤ Real.sqrt (3*(a^2+b^2+c^2)) := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (by linarith : 0 < a+b+c+Real.sqrt (3*(a^2+b^2+c^2)))
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  unfold lambda3 lambda2
  apply div_le_div_of_nonneg_right _ (le_of_lt hD)
  linarith

 theorem equal_covariances : lambda2 15 1 1 1 = lambda3 15 1 1 1 := by
  have hs : Real.sqrt (3*(1^2+1^2+1^2))=3 := by norm_num
  norm_num [lambda2,lambda3,hs]

#print axioms lambda2_ge_lambda3
#print axioms equal_covariances

end LeanMathProofs.Range1401_1450.N1432
