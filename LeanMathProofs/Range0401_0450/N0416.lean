import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0416

theorem increment_fraction (a b c d : ℤ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hab : 2*a<b) (hcd : 2*c<d) (hne : a*d ≠ c*b) :
    ((a:ℚ)+1)/(b:ℚ)+(c:ℚ)/(d:ℚ)<1 ∨
      (a:ℚ)/(b:ℚ)+((c:ℚ)+1)/(d:ℚ)<1 := by
  have hbq : (0:ℚ)<b := by exact_mod_cast hb
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have h1 : 2*a+1≤b := by omega
  have h2 : 2*c+1≤d := by omega
  have hmul1 : (2*a+1)*d ≤ b*d := Int.mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
  have hmul2 : (2*c+1)*b ≤ d*b := Int.mul_le_mul_of_nonneg_right h2 (le_of_lt hb)
  have hsum : 2*(a*d+c*b)+b+d ≤ 2*b*d := by linarith
  have aux : (a+1)*d+c*b < b*d ∨ a*d+(c+1)*b < b*d := by
    by_cases hbd : b<d
    · right; linarith
    by_cases hdb : d<b
    · left; linarith
    have heq : b=d := by omega
    have hac : a ≠ c := by
      intro h
      exact hne (by rw [h,heq])
    rcases lt_or_gt_of_ne hac with h | h
    · have hh : 2*a+3≤b := by omega
      have hmul : (2*a+3)*d ≤ b*d := Int.mul_le_mul_of_nonneg_right hh (le_of_lt hd)
      left; nlinarith
    · have hh : 2*c+3≤d := by omega
      have hmul : (2*c+3)*b ≤ d*b := Int.mul_le_mul_of_nonneg_right hh (le_of_lt hb)
      right; nlinarith
  rcases aux with h|h
  · left
    have hq : ((a:ℚ)+1)*d+c*b < (b:ℚ)*d := by exact_mod_cast h
    apply (lt_of_mul_lt_mul_right _ (le_of_lt (mul_pos hbq hdq)))
    field_simp [ne_of_gt hbq,ne_of_gt hdq]
    nlinarith
  · right
    have hq : (a:ℚ)*d+((c:ℚ)+1)*b < (b:ℚ)*d := by exact_mod_cast h
    apply (lt_of_mul_lt_mul_right _ (le_of_lt (mul_pos hbq hdq)))
    field_simp [ne_of_gt hbq,ne_of_gt hdq]
    nlinarith

#print axioms increment_fraction
end LeanMathProofs.Range0401_0450.N0416
