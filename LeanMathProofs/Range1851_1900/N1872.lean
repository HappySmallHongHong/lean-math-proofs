import Mathlib

/- PCHIPHermiteInterior — SciPy PchipInterpolator Notes Fritsch-Butland weighted harmonic derivative
Equally spaced PCHIP two local harmonic interior slopes, opposite-sign zero slope, exact Hermite derivative and conditional positivity; explicit four ordinates central midpoint.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.PchipInterpolator.html -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1872
def slope (u v : ℝ) := if u*v ≤ 0 then 0 else 2*u*v/(u+v)
def hermite (y v a b t : ℝ) := y+v*(3*t^2-2*t^3)+a*(t-2*t^2+t^3)+b*(t^3-t^2)
def bernsteinDeriv (v a b t : ℝ) := a*(1-t)^2+2*(3*v-a-b)*t*(1-t)+b*t^2
theorem positive_slopes (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
 slope u v=2*u*v/(u+v) ∧ 0 < slope u v := by
 rw [slope,if_neg (not_le.mpr (mul_pos hu hv))]
 constructor
 · rfl
 · positivity
theorem opposite_slopes (u v : ℝ) (h : u*v ≤ 0) : slope u v=0 := by simp [slope,h]
theorem deriv_identity (y v a b t : ℝ) :
 HasDerivAt (hermite y v a b) (bernsteinDeriv v a b t) t := by
 unfold hermite bernsteinDeriv
 convert (((hasDerivAt_const t y).add
  ((hasDerivAt_const t v).mul (((hasDerivAt_const t (3:ℝ)).mul ((hasDerivAt_id t).pow 2)).sub
  ((hasDerivAt_const t (2:ℝ)).mul ((hasDerivAt_id t).pow 3))))).add
  ((hasDerivAt_const t a).mul (((hasDerivAt_id t).sub ((hasDerivAt_const t (2:ℝ)).mul ((hasDerivAt_id t).pow 2))).add ((hasDerivAt_id t).pow 3)))).add
  ((hasDerivAt_const t b).mul (((hasDerivAt_id t).pow 3).sub ((hasDerivAt_id t).pow 2))) using 1
 simp only [id_eq]
 ring
theorem nonnegative_derivative (v a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ 3*v) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
 0 ≤ bernsteinDeriv v a b t := by
 unfold bernsteinDeriv
 have h1 : 0 ≤ 3*v-a-b := by linarith
 have h2 : 0 ≤ 1-t := by linarith
 positivity
theorem actual_middle : slope 1 2=4/3 ∧ slope 2 3=12/5 ∧
 slope 1 2+slope 2 3 ≤ 3*2 ∧ hermite 1 2 (slope 1 2) (slope 2 3) (1/2)=28/15 := by
 norm_num [slope,hermite]
#print axioms positive_slopes
#print axioms opposite_slopes
#print axioms deriv_identity
#print axioms nonnegative_derivative
#print axioms actual_middle
end LeanMathProofs.Range1851_1900.N1872
