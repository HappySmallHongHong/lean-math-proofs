import Mathlib
/- SiegelRepeatedMedianOutlier — SciPy siegelslopes Notes repeated median of pointwise pair slopes and residual intercept
Actual five ordered scalar pairs with four collinear points and arbitrary fifth ordinate, each good point's four-slope median exactly2; actual five-element median count uniqueness and intercept residuals. No empirical robustness guarantee.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.siegelslopes.html -/
namespace LeanMathProofs.Range2001_2050.N2002
def med4 (a b c d:ℚ) := (a+b+c+d-min (min a b) (min c d)-max (max a b) (max c d))/2
theorem threeEqual (k t:ℚ) : med4 k k k t=k := by
  unfold med4
  rw [min_self,max_self]
  rcases le_total k t with h|h
  · rw [min_eq_left h,min_self,max_eq_right h,max_eq_right h];ring
  · rw [min_eq_right h,min_eq_right h,max_eq_left h,max_self];ring
def slope (x y z w:ℚ) := (w-y)/(z-x)
theorem four_uncontaminated (t:ℚ) :
    med4 (slope 0 1 1 3) (slope 0 1 2 5) (slope 0 1 3 7) (slope 0 1 4 t)=2 ∧
    med4 (slope 1 3 0 1) (slope 1 3 2 5) (slope 1 3 3 7) (slope 1 3 4 t)=2 ∧
    med4 (slope 2 5 0 1) (slope 2 5 1 3) (slope 2 5 3 7) (slope 2 5 4 t)=2 ∧
    med4 (slope 3 7 0 1) (slope 3 7 1 3) (slope 3 7 2 5) (slope 3 7 4 t)=2 := by
  norm_num [slope,threeEqual]
-- The middle of a five-value multiset with four copies of k is k.
def middle5 (k t m : ℚ) :=
    3 ≤ ([k,k,k,k,t].filter (fun v => decide (v ≤ m))).length ∧
    3 ≤ ([k,k,k,k,t].filter (fun v => decide (m ≤ v))).length
theorem repeated_median_unique (k t m : ℚ) : middle5 k t m ↔ m=k := by
  constructor
  · intro h
    rcases lt_trichotomy m k with hl|he|hg
    · have hn : ¬k ≤ m := not_le_of_gt hl
      unfold middle5 at h
      by_cases ht : t ≤ m <;> simp [hn,ht] at h
    · exact he
    · have hn : ¬m ≤ k := not_le_of_gt hg
      unfold middle5 at h
      by_cases ht : m ≤ t <;> simp [hn,ht] at h
  · intro he
    subst m
    unfold middle5
    by_cases ht : t ≤ k <;> by_cases ht' : k ≤ t <;> simp [ht,ht']
theorem actual_intercept_residuals (t:ℚ) :
    (1:ℚ)-2*0=1 ∧ (3:ℚ)-2*1=1 ∧ (5:ℚ)-2*2=1 ∧ (7:ℚ)-2*3=1 ∧ middle5 1 (t-8) 1 := by
  norm_num [repeated_median_unique]
#print axioms threeEqual
#print axioms four_uncontaminated
#print axioms repeated_median_unique
#print axioms actual_intercept_residuals
end LeanMathProofs.Range2001_2050.N2002
