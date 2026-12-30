import Mathlib

/- EppsPulleyAffineThree — An Exhaustive Power Comparison of Normality Tests, Mathematics 2021 Eq(12) exact finite Epps-Pulley statistic; original 1983 DOI
Three observations with nonzero centered second moment, exact characteristic-function Gaussian kernel expression invariant under nonzero affine scale; nonconstant sample. No integral equivalence/asymptotics.
https://www.mdpi.com/2227-7390/9/7/788 -/

namespace LeanMathProofs.Range1751_1800.N1761
noncomputable section
-- Exact n=3 statistic from published finite Epps-Pulley expression.
def mean (a b c : ℝ) := (a+b+c)/3
def variance (a b c : ℝ) :=
 ((a-mean a b c)^2+(b-mean a b c)^2+(c-mean a b c)^2)/3
def stat (a b c : ℝ) :=
 let μ:=mean a b c;let v:=variance a b c
 1+3/Real.sqrt 3+(2/3)*(Real.exp (-(a-b)^2/(2*v))+Real.exp (-(a-c)^2/(2*v))+
 Real.exp (-(b-c)^2/(2*v)))-
 Real.sqrt 2*(Real.exp (-(a-μ)^2/(4*v))+Real.exp (-(b-μ)^2/(4*v))+Real.exp (-(c-μ)^2/(4*v)))
theorem mean_affine (a b c u t : ℝ) :
 mean (u*a+t) (u*b+t) (u*c+t)=u*mean a b c+t := by unfold mean;ring
theorem variance_affine (a b c u t : ℝ) :
 variance (u*a+t) (u*b+t) (u*c+t)=u^2*variance a b c := by
 unfold variance
 rw [mean_affine];ring
lemma ratio_cancel (u d v k : ℝ) (hu : u≠0) (hv : v≠0) (hk : k≠0) :
 -(u*d)^2/(k*(u^2*v)) = -d^2/(k*v) := by field_simp;ring
theorem affine_invariance (a b c u t : ℝ) (hu : u≠0) (hv : variance a b c≠0) :
 stat (u*a+t) (u*b+t) (u*c+t)=stat a b c := by
 unfold stat
 dsimp only
 rw [mean_affine,variance_affine]
 have h1 : u*a+t-(u*b+t)=u*(a-b) := by ring
 have h2 : u*a+t-(u*c+t)=u*(a-c) := by ring
 have h3 : u*b+t-(u*c+t)=u*(b-c) := by ring
 have h4 : u*a+t-(u*mean a b c+t)=u*(a-mean a b c) := by ring
 have h5 : u*b+t-(u*mean a b c+t)=u*(b-mean a b c) := by ring
 have h6 : u*c+t-(u*mean a b c+t)=u*(c-mean a b c) := by ring
 rw [h1,h2,h3,h4,h5,h6]
 rw [ratio_cancel u _ _ 2 hu hv (by norm_num),ratio_cancel u _ _ 2 hu hv (by norm_num),
 ratio_cancel u _ _ 2 hu hv (by norm_num),
 ratio_cancel u _ _ 4 hu hv (by norm_num),ratio_cancel u _ _ 4 hu hv (by norm_num),ratio_cancel u _ _ 4 hu hv (by norm_num)]
theorem nonzero_witness : variance (-1) 0 1=2/3 ∧ stat 1 3 5=stat (-1) 0 1 := by
 constructor
 · norm_num [variance,mean]
 · have h:=affine_invariance (-1) 0 1 2 3 (by norm_num) (by norm_num [variance,mean])
   norm_num at h
   exact h
#print axioms mean_affine
#print axioms variance_affine
#print axioms ratio_cancel
#print axioms affine_invariance
#print axioms nonzero_witness
end
end LeanMathProofs.Range1751_1800.N1761
