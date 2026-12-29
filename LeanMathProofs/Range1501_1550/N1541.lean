import Mathlib

namespace LeanMathProofs.Range1501_1550.N1541

/-- The right triangle from the given tangencies has legs 5 and 30-r and hypotenuse 5+r. -/
theorem radius (r : ℝ) (hr : 0<r) (hr' : r<18) :
    5^2+(30-r)^2=(5+r)^2 ↔ r=90/7 := by
  constructor
  · intro h; nlinarith
  · rintro rfl; norm_num
/-- Squared center-distance conditions from the three tangencies in Figure 3:
the small center is on the left of the origin at height 5, the medium
center is on the diameter, and the right tangency has x-coordinate 18. -/
theorem radius_from_center_distances (x q r : ℝ)
    (hx : x≤0)
    (small : x^2+5^2=13^2)
    (medium : q+r=18)
    (tangent : (q-x)^2+5^2=(5+r)^2) : r=90/7 := by
  have hxs : x^2=144 := by linarith
  have hprod : (x+12)*(x-12)=0 := by nlinarith
  have hx12 : x = -12 := by
    rcases mul_eq_zero.mp hprod with h|h <;> linarith
  rw [hx12] at tangent
  have hq : q=18-r := by linarith
  rw [hq] at tangent
  nlinarith

#print axioms radius

#print axioms radius_from_center_distances

end LeanMathProofs.Range1501_1550.N1541
