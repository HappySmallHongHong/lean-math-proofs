import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1238
/-! CMS COMC 1999 A7. Sector has radius r and arc length l, so
perimeter=2r+l and area=r*l/2. Show upper bound, equality, and attainable pair. -/
theorem max_area (r l : ℝ) (perimeter : 2*r+l=12) :
    r*l/2≤9 ∧ (r*l/2=9 ↔ r=3) := by
  have hl : l=12-2*r := by linarith
  rw [hl]
  constructor
  · nlinarith [sq_nonneg (r-3)]
  · constructor
    · intro he
      have hz : (r-3)^2=0 := by nlinarith
      have hzero : r-3=0 := pow_eq_zero hz
      linarith
    · intro hr
      rw [hr]
      norm_num
theorem feasible : ∃ r l : ℝ, 0<r ∧ 0<l ∧ 2*r+l=12 ∧ r*l/2=9 := by
  exact ⟨3,6,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms max_area
#print axioms feasible
end LeanMathProofs.Range1201_1250.N1238
