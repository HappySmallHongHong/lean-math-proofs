import Mathlib

namespace LeanMathProofs.Range1451_1500.N1480

-- Tangent AN is horizontal; center O=(0,r), P=(15,9) after aligning A=(0,0).
theorem tangent_radius (r : ℝ) :
    (15:ℝ)^2+(9-r)^2=r^2 ↔ r=17 := by
  constructor
  · intro h; nlinarith
  · rintro rfl; norm_num

#print axioms tangent_radius

end LeanMathProofs.Range1451_1500.N1480
