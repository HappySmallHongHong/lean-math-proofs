import Mathlib

/- HopkinsDimension — Wright R Journal 2022 eq H=sum u_i^d /sum(u_i^d+w_i^d), d=D
One selected point and one artificial point in explicit axis geometry: powered nearest distances, positive dimension monotonicity and complement; no statistical test or sampling assumptions asserted.
https://journal.r-project.org/articles/RJ-2022-055/ -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1815
def metric (d : ℕ) (u w : ℝ) := u^d/(u^d+w^d)
theorem complement (d : ℕ) (u w : ℝ) (hu : 0<u) (hw : 0<w) :
 metric d u w + metric d w u = 1 := by
 unfold metric
 have h : u^d+w^d≠0 := ne_of_gt (by positivity)
 rw [add_comm (w^d) (u^d),← add_div,div_self h]
theorem dimension_shrinks (d : ℕ) (u w : ℝ) (hu : 0<u) (huw : u<w) :
 metric (d+1) u w < metric d u w := by
 have hw : 0<w:=lt_trans hu huw
 unfold metric
 apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
 rw [pow_succ,pow_succ]
 have h := mul_pos (mul_pos (pow_pos hu d) (pow_pos hw d)) (sub_pos.mpr huw)
 nlinarith
def sampledNearest := min (|(0:ℝ)-2|) (|(0:ℝ)-5|)
def generatedNearest := min (|(1:ℝ)-0|) (min (|(1:ℝ)-2|) (|(1:ℝ)-5|))
theorem actual_distances : sampledNearest=2 ∧ generatedNearest=1 := by norm_num [sampledNearest,generatedNearest,min_def]
theorem axis_witness : metric 1 generatedNearest sampledNearest=1/3 ∧ metric 2 generatedNearest sampledNearest=1/5 := by rw [actual_distances.1,actual_distances.2]; norm_num [metric]
def axisDistance (a b : ℝ) := Real.sqrt ((a-b)^2+(0:ℝ)^2)
theorem axis_preserves (a b : ℝ) : axisDistance a b=|a-b| := by simp [axisDistance,Real.sqrt_sq_eq_abs]
#print axioms complement
#print axioms dimension_shrinks
#print axioms actual_distances
#print axioms axis_witness

#print axioms axis_preserves
end LeanMathProofs.Range1801_1850.N1815
