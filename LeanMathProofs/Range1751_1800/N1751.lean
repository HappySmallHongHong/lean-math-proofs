import Mathlib

/- AndersonDarlingTwo — NIST Engineering Statistics Handbook §1.3.5.14 explicit ordered CDF log statistic
Two ordered interior CDF values p,q, reflection invariance, minimum at 1/4,3/4 via weighted log inequality. No distributional critical value claim.
https://www.itl.nist.gov/div898/handbook/eda/section3/eda35e.htm -/

namespace LeanMathProofs.Range1751_1800.N1751
noncomputable section
-- NIST official Anderson-Darling finite ordered CDF formula, N=2.
def statistic (p q : ℝ) :=
 -2-(Real.log p+Real.log (1-q))/2-3*(Real.log q+Real.log (1-p))/2
theorem reflection (p q : ℝ) : statistic (1-q) (1-p)=statistic p q := by
  unfold statistic
  have hp : 1-(1-p)=p := by ring
  have hq : 1-(1-q)=q := by ring
  rw [hp,hq]; ring
lemma weighted_log_max (x : ℝ) (hx : 0<x) (h1 : x<1) :
 Real.log x+3*Real.log (1-x) ≤ Real.log (1/4)+3*Real.log (3/4) := by
 have a : 0<x/(1/4) := by positivity
 have b : 0<(1-x)/(3/4) := by exact div_pos (by linarith) (by norm_num)
 have ha := Real.log_le_sub_one_of_pos a
 have hb := Real.log_le_sub_one_of_pos b
 rw [Real.log_div (ne_of_gt hx) (by norm_num : (1/4:ℝ)≠0)] at ha
 rw [Real.log_div (by linarith : 1-x≠0) (by norm_num : (3/4:ℝ)≠0)] at hb
 linarith
theorem optimal_two_points (p q : ℝ) (hp : 0<p) (hq : q<1) (hpq : p≤q) :
 statistic (1/4) (3/4) ≤ statistic p q := by
 have h1 := weighted_log_max p hp (by linarith)
 have h2 := weighted_log_max (1-q) (by linarith) (by linarith)
 have he : 1-(1-q)=q := by ring
 rw [he] at h2
 unfold statistic
 norm_num
 linarith
theorem admissible_witness : (0:ℝ)<1/4 ∧ (1/4:ℝ)<3/4 ∧ (3/4:ℝ)<1 := by norm_num
#print axioms reflection
#print axioms weighted_log_max
#print axioms optimal_two_points
#print axioms admissible_witness
end
end LeanMathProofs.Range1751_1800.N1751
