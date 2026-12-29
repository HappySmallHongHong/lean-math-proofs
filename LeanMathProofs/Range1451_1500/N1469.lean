import Mathlib

namespace LeanMathProofs.Range1451_1500.N1469

-- Coordinates of the center; a midpoint of a radius is at half the original radius.
theorem radius_unique (x y r : ℝ) (hr : 0 ≤ r)
    (hp : (x-4)^2+(y-1)^2=(r/2)^2)
    (hq : (x-7)^2+(y+8)^2=(r/2)^2)
    (ht : (x-10)^2+(y-1)^2=(r/2)^2) :
    x=7 ∧ y= -3 ∧ r=10 := by
  have hx : x=7 := by nlinarith [hp,ht]
  have hy : y= -3 := by rw [hx] at hp hq; nlinarith
  rw [hx,hy] at hp
  have hh : (r-10)*(r+10)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h|h <;> constructor <;> try assumption
  · exact ⟨hy, by linarith⟩
  · exfalso; linarith
theorem radius_witness :
   ((7:ℝ)-4)^2+(-3-1)^2=(10/2)^2 ∧
   ((7:ℝ)-7)^2+(-3+8)^2=(10/2)^2 ∧
   ((7:ℝ)-10)^2+(-3-1)^2=(10/2)^2 := by norm_num

#print axioms radius_unique
#print axioms radius_witness

end LeanMathProofs.Range1451_1500.N1469
