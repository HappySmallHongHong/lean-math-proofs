import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1431

def norm2 (p : ℝ) := p^2+(1-p)^2
def inner (p q : ℝ) := p*q+(1-p)*(1-q)
def score (p q : ℝ) := inner p q / Real.sqrt (norm2 q)

 theorem strict_squared_propriety (p q : ℝ) (h : p ≠ q) : score p q ^ 2 < norm2 p := by
  have hq : 0 < norm2 q := by unfold norm2; nlinarith [sq_nonneg (q-1/2)]
  have hs : Real.sqrt (norm2 q) ^ 2 = norm2 q := Real.sq_sqrt (le_of_lt hq)
  have hn : 0 < (p-q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hid : norm2 p * norm2 q - inner p q ^ 2 = (p-q)^2 := by unfold norm2 inner; ring
  unfold score
  rw [div_pow, hs]
  exact (div_lt_iff₀ hq).2 (by linarith)

 theorem truth_is_exact (p : ℝ) : score p p ^ 2 = norm2 p := by
  have hp : 0 < norm2 p := by unfold norm2; nlinarith [sq_nonneg (p-1/2)]
  have h : inner p p = norm2 p := by unfold norm2 inner; ring
  rw [score, h, div_pow, Real.sq_sqrt (le_of_lt hp)]
  field_simp
  ring

 theorem distinct_forecast : score (1/4) (3/4)^2 < norm2 (1/4) := by
  apply strict_squared_propriety
  norm_num

theorem proper_binary_score (p q : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : p ≠ q) :
    score p q < score p p := by
  have hsq := strict_squared_propriety p q h
  have htruth := truth_is_exact p
  have hnon : 0 ≤ score p q := by
    unfold score inner
    exact div_nonneg (add_nonneg (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))) (Real.sqrt_nonneg _)
  have hnon' : 0 ≤ score p p := by
    unfold score inner
    exact div_nonneg (add_nonneg (mul_nonneg hp hp) (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp1))) (Real.sqrt_nonneg _)
  by_contra! hge
  nlinarith [mul_nonneg (sub_nonneg.mpr hge) (add_nonneg hnon hnon')]

#print axioms proper_binary_score
#print axioms strict_squared_propriety
#print axioms truth_is_exact
#print axioms distinct_forecast

end LeanMathProofs.Range1401_1450.N1431
