import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Euclid 2019 Q6(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html
Normalize A=(0,0), B=(0,h), C=(b,h), D=(a,0).
A nondegenerate trapezoid satisfies a,b,h>0. Its three consecutive lengths
AD,AB,BC have a common geometric ratio r. The conclusion is the dot
product of AC=(b,h) and BD=(a,-h).
-/
namespace LeanMathProofs.Range0101_0150.N0108
theorem diagonals_perpendicular (a b h r : ℝ)
    (ha : 0<a) (hb : 0<b) (hh : 0<h)
    (hgeo : h=a*r ∧ b=h*r) : b*a+h*(-h)=0 := by
  have hr : 0<r := by
    by_contra hn
    have hr' : r≤0 := le_of_not_gt hn
    have hp : a*r≤0 := mul_nonpos_of_nonneg_of_nonpos ha.le hr'
    linarith [hgeo.1]
  have hbn : 0 < h*r := by rw [← hgeo.2]; exact hb
  -- Use the two ratio equalities directly, with positivity preserving nondegeneracy.
  calc
    b*a+h*(-h) = (h*r)*a-h*h := by rw [hgeo.2]; ring
    _ = h*(a*r)-h*h := by ring
    _ = 0 := by rw [← hgeo.1]; ring
#print axioms diagonals_perpendicular
end LeanMathProofs.Range0101_0150.N0108
