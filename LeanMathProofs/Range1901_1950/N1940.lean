import Mathlib

/- SauvolaScalarThreshold — scikit-image threshold_sauvola formula T=m(1+k(s/R−1))
Three scalar local population moments and Sauvola threshold comparison/positive scaling, explicit strict flip using valid variances; no image or classification application.
https://scikit-image.org/docs/stable/api/skimage.filters.html#skimage.filters.threshold_sauvola -/
namespace LeanMathProofs.Range1901_1950.N1940
noncomputable def T (m s r k : ℝ) := m*(1+k*(s/r-1))
theorem local_moments (m d : ℝ) :
    ((m-d)+m+(m+d))/3=m ∧ (((m-d-m)^2+(m-m)^2+(m+d-m)^2)/3)=2*d^2/3 := by
  constructor <;> ring
theorem comparison (m s r k : ℝ) (hm : 0 < m) (hr : 0 < r) (hk : 0 < k) :
    T m s r k < m ↔ s < r := by
  unfold T
  constructor
  · intro h
    by_contra! hs
    have hx : 0 ≤ s/r-1 := by rw [sub_nonneg,le_div_iff₀ hr]; linarith
    nlinarith [mul_nonneg hk.le hx, mul_nonneg hm.le (mul_nonneg hk.le hx)]
  · intro h
    have hx : 0 < 1-s/r := by rw [sub_pos,div_lt_iff₀ hr]; linarith
    nlinarith [mul_pos hm (mul_pos hk hx)]
theorem scale (m s r k t : ℝ) (ht : 0 < t) (hr : 0 < r) :
    T (t*m) (t*s) (t*r) k=t*T m s r k := by
  unfold T
  field_simp
  ring
theorem flip : T 10 (Real.sqrt (2/3)) 1 (1/2) < 10 ∧
    10 < T 10 (Real.sqrt (8/3)) 1 (1/2) := by
  have h1 := Real.sq_sqrt (show 0 ≤ (2:ℝ)/3 by norm_num)
  have h2 := Real.sq_sqrt (show 0 ≤ (8:ℝ)/3 by norm_num)
  constructor
  · apply (comparison 10 _ 1 (1/2) (by norm_num) (by norm_num) (by norm_num)).2
    nlinarith [Real.sqrt_nonneg (2/3)]
  · unfold T
    nlinarith [Real.sqrt_nonneg (8/3)]
#print axioms local_moments
#print axioms comparison
#print axioms scale
#print axioms flip
end LeanMathProofs.Range1901_1950.N1940
