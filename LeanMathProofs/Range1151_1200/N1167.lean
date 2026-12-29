import Mathlib.Tactic
/-! CMS COMC 2003 A6, exam p.2. Defined reciprocal floor expressions.
https://cms.math.ca/wp-content/uploads/2024/06/comc2003-exam-en.pdf#page=2 -/
namespace LeanMathProofs.Range1151_1200.N1167
theorem solution (x:ℝ) :
    (x≠0 ∧ ⌊3/x⌋+⌊4/x⌋=5) ↔ 1<x ∧ x≤4/3 := by
  constructor
  · rintro ⟨hn,h⟩
    have hx:0<x := by
      by_contra! hneg
      have hxneg:x<0 := lt_of_le_of_ne hneg hn
      have h3:⌊3/x⌋≤0 := Int.floor_le_iff.mpr (by simp; have := div_neg_of_pos_of_neg (show (0:ℝ)<3 by norm_num) hxneg; linarith)
      have h4:⌊4/x⌋≤0 := Int.floor_le_iff.mpr (by simp; have := div_neg_of_pos_of_neg (show (0:ℝ)<4 by norm_num) hxneg; linarith)
      omega
    have hlow:1<x := by
      by_contra! hh
      have h3:(3:ℤ)≤⌊3/x⌋ := Int.le_floor.mpr (by norm_num; apply (le_div_iff₀ hx).mpr; linarith)
      have h4:(4:ℤ)≤⌊4/x⌋ := Int.le_floor.mpr (by norm_num; apply (le_div_iff₀ hx).mpr; linarith)
      omega
    have hhi:x≤4/3 := by
      by_contra! hh
      have h3:⌊3/x⌋≤2 := Int.floor_le_iff.mpr (by norm_num; apply (div_lt_iff₀ hx).mpr; linarith)
      have h4:⌊4/x⌋≤2 := Int.floor_le_iff.mpr (by norm_num; apply (div_lt_iff₀ hx).mpr; linarith)
      omega
    exact ⟨hlow,hhi⟩
  · rintro ⟨hl,hu⟩
    have hx:0<x := by linarith
    have h3lo:(2:ℤ)≤⌊3/x⌋ := Int.le_floor.mpr (by norm_num; apply (le_div_iff₀ hx).mpr; linarith)
    have h3hi:⌊3/x⌋≤2 := Int.floor_le_iff.mpr (by norm_num; apply (div_lt_iff₀ hx).mpr; linarith)
    have h4lo:(3:ℤ)≤⌊4/x⌋ := Int.le_floor.mpr (by norm_num; apply (le_div_iff₀ hx).mpr; linarith)
    have h4hi:⌊4/x⌋≤3 := Int.floor_le_iff.mpr (by norm_num; apply (div_lt_iff₀ hx).mpr; linarith)
    exact ⟨hx.ne',by omega⟩
#print axioms solution
end LeanMathProofs.Range1151_1200.N1167
