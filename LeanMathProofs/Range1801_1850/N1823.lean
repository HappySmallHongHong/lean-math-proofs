import Mathlib

/- GMSDUniformMismatch — Xue et al arXiv1308.3052 Eqs GMS/GMSD
Two-position gradient magnitude similarity and population dispersion; exact GMSD square, zero criterion, uniform mismatch and actual repeated-row Prewitt magnitude witness (gradient-map stage, no perceptual quality claim).
https://arxiv.org/pdf/1308.3052 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1823
def gms (a b c : ℝ) := (2*a*b+c)/(a^2+b^2+c)
def variance (s t : ℝ) := ((s-(s+t)/2)^2+(t-(s+t)/2)^2)/2
def gmsd2 (a b d e c : ℝ) := variance (gms a b c) (gms d e c)
theorem variance_exact (s t : ℝ) : variance s t=(s-t)^2/4 := by unfold variance; ring
theorem gms_gap (a b c : ℝ) (hc : 0<c) :
 1-gms a b c=(a-b)^2/(a^2+b^2+c) := by
 have h : a^2+b^2+c≠0 := ne_of_gt (by positivity)
 unfold gms; field_simp; ring
theorem zero_iff_same_local_score (a b d e c : ℝ) :
 gmsd2 a b d e c=0 ↔ gms a b c=gms d e c := by
 unfold gmsd2; rw [variance_exact]; constructor
 · intro h
   have h0 : (gms a b c-gms d e c)^2=0 := by linarith
   exact sub_eq_zero.mp (pow_eq_zero h0)
 · intro h; rw [h]; ring
theorem uniform_mismatch : gms 1 2 1=5/6 ∧ gmsd2 1 2 1 2 1=0 ∧ gms 1 2 1<1 := by norm_num [gms,gmsd2,variance]
def repeatedRowMagnitude (l r : ℝ) := Real.sqrt (((l-r)/3+(l-r)/3+(l-r)/3)^2+0^2)
def gmsd (a b d e c : ℝ) := Real.sqrt (gmsd2 a b d e c)
theorem actual_gradient_signals :
 repeatedRowMagnitude 0 1=1 ∧ repeatedRowMagnitude 1 2=1 ∧
 repeatedRowMagnitude 0 2=2 ∧ repeatedRowMagnitude 2 4=2 ∧ gmsd 1 2 1 2 1=0 := by
 norm_num [repeatedRowMagnitude,gmsd,gmsd2,gms,variance]
#print axioms variance_exact
#print axioms gms_gap
#print axioms zero_iff_same_local_score
#print axioms uniform_mismatch
#print axioms actual_gradient_signals
end LeanMathProofs.Range1801_1850.N1823
