import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1376
/-! UKMT Hamilton2026 Q5. Fractions x/a+b/x sum to 2 for positive integers x,a,b, and still sum to 2 when x is replaced in both places by x+10.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Paper_2026.pdf#page=3 -/
theorem classify (x a b : ℤ) (hx : 0<x) (ha : 0<a) (_hb : 0<b)
    (h1 : x*x+a*b=2*a*x)
    (h2 : (x+10)*(x+10)+a*b=2*a*(x+10)) :
    x=20 ∧ a=25 ∧ b=24 := by
  have hax : a=x+5 := by nlinarith only [h1,h2]
  have hp : a*(a-b)=25 := by nlinarith only [h1,hax,congrArg (fun z:ℤ=>z*z) hax]
  have hpos : 0<a-b := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos ha.le hh
    linarith
  have hbound : a≤25 := by
    have := mul_le_mul_of_nonneg_left (show 1≤a-b by omega) ha.le
    nlinarith
  have hlow : 5<a := by omega
  interval_cases a <;> norm_num at hp <;> omega
theorem fractions (x a b : ℤ) (hx : 0<x) (ha : 0<a) (hb : 0<b)
    (h1 : (x:ℚ)/a+(b:ℚ)/x=2)
    (h2 : ((x:ℚ)+10)/a+(b:ℚ)/((x:ℚ)+10)=2) :
    x=20 ∧ a=25 ∧ b=24 := by
  have hx' : (0:ℚ)<x := by exact_mod_cast hx
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hx10 : (0:ℚ)<(x:ℚ)+10 := by linarith
  field_simp [ne_of_gt hx',ne_of_gt ha'] at h1
  field_simp [ne_of_gt hx10,ne_of_gt ha'] at h2
  apply classify x a b hx ha hb
  · exact_mod_cast (show (x:ℚ)*x+(a:ℚ)*b=2*(a:ℚ)*x by nlinarith only [h1])
  · exact_mod_cast (show ((x:ℚ)+10)*((x:ℚ)+10)+(a:ℚ)*b=2*(a:ℚ)*((x:ℚ)+10) by nlinarith only [h2])
theorem attainable : (20:ℚ)/25+24/20=2 ∧ (30:ℚ)/25+24/30=2 := by norm_num
#print axioms classify
#print axioms fractions
#print axioms attainable
end LeanMathProofs.Range1351_1400.N1376
