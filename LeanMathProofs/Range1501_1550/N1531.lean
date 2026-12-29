import Mathlib

namespace LeanMathProofs.Range1501_1550.N1531

theorem reciprocal (z : ℝ) (hz : z ≠ 0) (h1 : z ≠ 1) :
    1/z + 1/(z^2-z) = 1/20 ↔ z=21 := by
  have h2 : z^2-z ≠ 0 := by
    rw [show z^2-z = z*(z-1) by ring]
    exact mul_ne_zero hz (sub_ne_zero.mpr h1)
  constructor
  · intro h
    field_simp [hz,h2] at h
    have hp : z*(z-21)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hz)
  · rintro rfl
    norm_num
#print axioms reciprocal

end LeanMathProofs.Range1501_1550.N1531
