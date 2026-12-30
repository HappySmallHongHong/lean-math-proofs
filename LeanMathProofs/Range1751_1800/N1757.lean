import Mathlib

/- RogersSatchellRange — Rogers Satchell author copy, PDF p3 Eq(2), log high/low/close relative to open
Finite h≥0≥l and l≤c≤h, nonnegative estimator bounded by squared log range and reflection; unequal extrema witness, zero endpoint allowed. Pure math not stochastic unbiasedness or finance advice.
https://skokholm.co.uk/wp-content/uploads/2016/01/R_Satchell_HLOC.pdf -/

namespace LeanMathProofs.Range1751_1800.N1757
noncomputable section
-- Rogers and Satchell log high h, log low l, log close c
-- all relative to opening (zero). Pure finite algebra, no market advice.
def estimate (h l c : ℝ) := h*(h-c)+l*(l-c)
theorem nonnegative (h l c : ℝ) (hh : 0≤h) (hl : l≤0) (hc : l≤c) (hc' : c≤h) :
 0≤estimate h l c := by
 unfold estimate
 exact add_nonneg (mul_nonneg hh (sub_nonneg.mpr hc')) (mul_nonneg_of_nonpos_of_nonpos hl (sub_nonpos.mpr hc))
theorem gap_from_range (h l c : ℝ) (hh : 0≤h) (hl : l≤0) (hc : l≤c) (hc' : c≤h) :
 estimate h l c≤(h-l)^2 := by
 have h1:=mul_nonneg hh (sub_nonneg.mpr hc)
 have h2:=mul_nonneg (neg_nonneg.mpr hl) (sub_nonneg.mpr hc')
 unfold estimate
 nlinarith
theorem reflection (h l c : ℝ) : estimate (-l) (-h) (-c)=estimate h l c := by unfold estimate;ring
theorem witness : estimate 2 (-1) 1=4 ∧ estimate 2 0 2=0 ∧ estimate 2 (-1) 1<(2-(-1))^2 := by norm_num [estimate]
#print axioms nonnegative
#print axioms gap_from_range
#print axioms reflection
#print axioms witness
end
end LeanMathProofs.Range1751_1800.N1757
