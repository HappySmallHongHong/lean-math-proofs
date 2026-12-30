import Mathlib
namespace LeanMathProofs.Range1701_1750.N1729
/- Aliabadi, JCMCC131 (2026), Lemma2.1 Eq(1): same-position nonzero digit cancellation. -/
def num (a h b B : ℚ) := (10*a+h)*B+b
def shortened (a b B : ℚ) := a*B+b
theorem vertical_iff (a b c d h B : ℚ) (hB : 0<B)
    (hD : num c h d B ≠ 0) (hD' : shortened c d B ≠ 0) :
    num a h b B / num c h d B = shortened a b B / shortened c d B ↔
      (9*a+h)*d-(9*c+h)*b = h*(a-c)*B := by
  rw [div_eq_div_iff hD hD']
  unfold num shortened
  constructor
  · intro he
    have hmul : B*((9*a+h)*d-(9*c+h)*b-h*(a-c)*B)=0 := by linear_combination he
    have hzero := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hB)
    linarith
  · intro he
    have hx : B*((9*a+h)*d-(9*c+h)*b-h*(a-c)*B)=0 := by
      rw [sub_eq_zero.mpr he,mul_zero]
    linear_combination hx
theorem exact_example : num 1 6 6 10 / num 6 6 4 10 =
    shortened 1 6 10 / shortened 6 4 10 ∧ (9*1+6)*4-(9*6+6)*6 = (-300:ℚ) := by
  norm_num [num,shortened]
#print axioms vertical_iff
#print axioms exact_example
end LeanMathProofs.Range1701_1750.N1729
