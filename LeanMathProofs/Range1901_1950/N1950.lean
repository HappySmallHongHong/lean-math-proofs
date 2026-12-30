import Mathlib

/- SammonPairWeightReversal — CRAN MASS src/MASS.c VR_sammon lines54–69 exact stress
Actual line-distance toy embeddings, ordinary vs reciprocal-input-weighted stress ranking reversal; weighted quadratic scale formula and unique minimizer.
https://raw.githubusercontent.com/cran/MASS/master/src/MASS.c -/
namespace LeanMathProofs.Range1901_1950.N1950
noncomputable def dist (x : ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ := (|x.1-x.2.1|,|x.1-x.2.2|,|x.2.1-x.2.2|)
noncomputable def ordinary (e : ℝ×ℝ×ℝ) := (e.1-1)^2+(e.2.1-3)^2+(e.2.2-2)^2
noncomputable def weighted (e : ℝ×ℝ×ℝ) := ((e.1-1)^2+(e.2.1-3)^2/3+(e.2.2-2)^2/2)/6
theorem actual_reversal :
    ordinary (dist (0,1,21/5))=72/25 ∧ ordinary (dist (0,2,3))=2 ∧
    weighted (dist (0,1,21/5))=1/5 ∧ weighted (dist (0,2,3))=1/4 := by norm_num [dist,ordinary,weighted,abs_of_nonpos]
theorem scale_gap (A B C t : ℝ) (ha : 0 < A) :
    A*t^2-2*B*t+C-(A*(B/A)^2-2*B*(B/A)+C)=A*(t-B/A)^2 := by
  field_simp
  ring
theorem unique_scale_min (A B C t : ℝ) (ha : 0 < A) (ht : t ≠ B/A) :
    A*(B/A)^2-2*B*(B/A)+C < A*t^2-2*B*t+C := by
  have h := scale_gap A B C t ha
  have hpos := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  linarith
theorem weighted_quadratic (a b c t : ℝ) :
    weighted (t*a,t*b,t*c)=( (a^2+b^2/3+c^2/2)*t^2-2*(a+b+c)*t+6 )/6 := by
  unfold weighted
  ring
#print axioms weighted_quadratic
#print axioms actual_reversal
#print axioms scale_gap
#print axioms unique_scale_min
end LeanMathProofs.Range1901_1950.N1950
