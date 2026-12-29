import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-!
# Euclid 2016 Q9(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html
Normalize the square with diagonal A=(0,0), C=(L,0) and D=(L/2,L/2)
(using reflection if needed), L=x+y+z>0. Along AC, E=(x,0),
F=(x+y,0), with x,z≥0 and y>0. The angle EDF=45° means the dot
product of DE and DF equals the positive determinant L*y/2,
since sine and cosine at 45° coincide.
-/
namespace LeanMathProofs.Range0151_0200.N0173
theorem diagonal_division (x y z L : ℝ)
    (_hx : 0≤x) (_hy : 0<y) (_hz : 0≤z) (_hL : 0<L)
    (hdiag : L=x+y+z)
    (hangle : (x-L/2)*(x+y-L/2)+(L/2)^2=L*y/2) :
    y^2=x^2+z^2 := by
  rw [hdiag] at hangle
  nlinarith only [hangle]
#print axioms diagonal_division
end LeanMathProofs.Range0151_0200.N0173
