import Mathlib

/- RaoStirlingClone — Scientometrics 2023 exact RS=1-sum Sij Pi Pj
Three-category Rao-Stirling similarity matrix and probability vector; exact invariance under splitting one category into perfectly similar clones with identical cross-similarities and positive example.
https://link.springer.com/article/10.1007/s11192-023-04822-2 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1822
def orig (p q r a b c : ℝ) :=
 1-(p^2+q^2+r^2+2*a*p*q+2*b*p*r+2*c*q*r)
def cloned (x y q r a b c : ℝ) :=
 1-(x^2+y^2+q^2+r^2+2*x*y+2*a*x*q+2*a*y*q+2*b*x*r+2*b*y*r+2*c*q*r)
theorem split_invariant (x y q r a b c : ℝ) : cloned x y q r a b c=orig (x+y) q r a b c := by unfold orig cloned; ring
theorem dissimilarity_form (p q r a b c : ℝ) (h : p+q+r=1) :
 orig p q r a b c=2*((1-a)*p*q+(1-b)*p*r+(1-c)*q*r) := by
 unfold orig
 have hsq := congrArg (fun z:ℝ => z^2) h
 nlinarith
theorem nonnegative (p q r a b c : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (h : p+q+r=1)
 (ha : a≤1) (hb : b≤1) (hc : c≤1) : 0≤orig p q r a b c := by
 rw [dissimilarity_form p q r a b c h]
 have ha' := sub_nonneg.mpr ha
 have hb' := sub_nonneg.mpr hb
 have hc' := sub_nonneg.mpr hc
 positivity
theorem witness :
 orig (1/2) (1/3) (1/6) (1/2) 0 (1/4) = cloned (1/8) (3/8) (1/3) (1/6) (1/2) 0 (1/4) ∧
 0<orig (1/2) (1/3) (1/6) (1/2) 0 (1/4) := by norm_num [orig,cloned]
#print axioms split_invariant
#print axioms dissimilarity_form
#print axioms nonnegative
#print axioms witness
end LeanMathProofs.Range1801_1850.N1822
