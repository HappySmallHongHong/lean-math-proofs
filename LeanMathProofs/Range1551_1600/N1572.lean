import Mathlib
namespace LeanMathProofs.Range1551_1600.N1572
noncomputable def effective (a b d e : ℝ) := (a+b)^2/(a^2/d+b^2/e)
theorem upperGap (a b d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (d+e)*(a^2/d+b^2/e)-(a+b)^2 = (a*e-b*d)^2/(d*e) := by
  field_simp; ring
theorem effectiveUpper (a b d e : ℝ) (hd : 0<d) (he : 0<e)
    (h : 0 < a^2/d+b^2/e) :
    effective a b d e ≤ d+e ∧
    (effective a b d e = d+e ↔ a*e=b*d) := by
  have hg := upperGap a b d e (ne_of_gt hd) (ne_of_gt he)
  have hh : 0<d*e := by positivity
  constructor
  · apply (div_le_iff₀ h).mpr
    have := div_nonneg (sq_nonneg (a*e-b*d)) hh.le
    linarith
  · unfold effective
    rw [div_eq_iff h.ne']
    constructor
    · intro heq
      have hz : (a*e-b*d)^2/(d*e)=0 := by linarith
      have hz' : (a*e-b*d)^2=0 := (div_eq_zero_iff.mp hz).resolve_right hh.ne'
      have := sq_eq_zero_iff.mp hz'
      linarith
    · intro heq
      rw [sub_eq_zero.mpr heq, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div] at hg
      linarith
theorem effectiveLower (a b d e : ℝ) (hd : 0<d) (he : 0<e)
    (ha : 0≤a) (hb : 0≤b) (h : 0 < a^2/d+b^2/e) :
    min d e ≤ effective a b d e := by
  unfold effective
  apply (le_div_iff₀ h).mpr
  have ha' : (min d e)*(a^2/d) ≤ a^2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left d e) (div_nonneg (sq_nonneg a) hd.le)
    calc
      _ ≤ d*(a^2/d) := hh
      _ = _ := by field_simp
  have hb' : (min d e)*(b^2/e) ≤ b^2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right d e) (div_nonneg (sq_nonneg b) he.le)
    calc
      _ ≤ e*(b^2/e) := hh
      _ = _ := by field_simp
  rw [mul_add]
  nlinarith [mul_nonneg ha hb]
#print axioms upperGap
#print axioms effectiveUpper
#print axioms effectiveLower
end LeanMathProofs.Range1551_1600.N1572
