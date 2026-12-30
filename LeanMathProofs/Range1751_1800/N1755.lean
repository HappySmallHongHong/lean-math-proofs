import Mathlib

/- BarratWeightedEgoThree — Barrat et al arXiv:cond-mat/0311416 p5 Eq(5), ordered weighted triangles
Positive three incident weights, one closed alter-pair; reduce ordered triangle sum, strictly decreases as third dangling edge weight grows, uniform weights recover 1/3. Abstract graph only.
https://arxiv.org/pdf/cond-mat/0311416 -/

namespace LeanMathProofs.Range1751_1800.N1755
noncomputable section
-- Barrat et al.: ego has exactly three neighbors (positive weights a,b,c);
-- among alters only first-second edge exists. Ordered triples give numerator a+b.
def weighted (a b c : ℝ) := (a+b)/(2*(a+b+c))
def sourceOrdered (a b c : ℝ) := ((a+b)/2+(b+a)/2)/(2*(a+b+c))
theorem source_reduction (a b c : ℝ) : sourceOrdered a b c=weighted a b c := by
 unfold sourceOrdered weighted
 congr 1; ring
theorem dangling_weight (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : c<d) :
 weighted a b d<weighted a b c ∧ weighted a b c<1/2 := by
 have h1 : 0<2*(a+b+c) := by positivity
 have h2 : 0<2*(a+b+d) := by linarith
 unfold weighted
 constructor
 · apply (div_lt_div_iff₀ h2 h1).2
   nlinarith [mul_pos (show 0<a+b by linarith) (sub_pos.mpr hd)]
 · apply (div_lt_iff₀ h1).2
   linarith
theorem nonconstant_witness : weighted 1 2 3=1/4 ∧ weighted 1 2 6=1/6 ∧ weighted 1 1 1=1/3 := by norm_num [weighted]
#print axioms source_reduction
#print axioms dangling_weight
#print axioms nonconstant_witness
end
end LeanMathProofs.Range1751_1800.N1755
