import Mathlib

/- TukeyGHSkew — NIST Dataplot GHCDF alt ghppf formula
Tukey g-and-h transformed normal-score coordinate for nonzero shape g; location reflection and strict positive skew displacement for g,z>0; no quantile distribution existence asserted.
https://www.itl.nist.gov/div898/software/dataplot/refman2/auxillar/ghcdf.htm -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1816
def transform (a b g h z : ℝ) := a+b*((Real.exp (g*z)-1)/g)*Real.exp (h*z^2/2)
theorem reflection (a b g h z : ℝ) (hg : g≠0) :
 transform a b (-g) h (-z) = 2*a-transform a b g h z := by
 unfold transform; rw [neg_mul_neg,neg_sq]; field_simp [hg]; ring
theorem strict_skew (a b g h z : ℝ) (hb : 0<b) (hg : 0<g) (hz : 0<z) :
 2*a<transform a b g h z+transform a b g h (-z) := by
 have ht : 1<Real.exp (g*z) := Real.one_lt_exp_iff.mpr (mul_pos hg hz)
 have hpos := Real.exp_pos (g*z)
 have hr : 0<Real.exp (g*z)+Real.exp (-(g*z))-2 := by
   rw [Real.exp_neg]
   have hd : 0<(Real.exp (g*z)-1)^2 / Real.exp (g*z) := div_pos (sq_pos_of_pos (sub_pos.mpr ht)) hpos
   have hi : Real.exp (g*z)+(Real.exp (g*z))⁻¹-2=(Real.exp (g*z)-1)^2/Real.exp (g*z) := by field_simp; ring
   rw [hi]; exact hd
 unfold transform
 rw [neg_sq,mul_neg]
 have he : 0<Real.exp (h*z^2/2) := Real.exp_pos _
 have hprod := mul_pos (mul_pos hb (div_pos hr hg)) he
 have hid : a+b*((Real.exp (g*z)-1)/g)*Real.exp (h*z^2/2)+(a+b*((Real.exp (-(g*z))-1)/g)*Real.exp (h*z^2/2))-2*a = b*((Real.exp (g*z)+Real.exp (-(g*z))-2)/g)*Real.exp (h*z^2/2) := by ring
 linarith [hid]
theorem witness : 0<transform 0 1 1 1 1+transform 0 1 1 1 (-1) := by
 simpa using strict_skew 0 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
#print axioms reflection
#print axioms strict_skew
#print axioms witness
end LeanMathProofs.Range1801_1850.N1816
