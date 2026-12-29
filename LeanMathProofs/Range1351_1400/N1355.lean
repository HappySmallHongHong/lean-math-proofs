import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1355
/-! UKMT Cayley2026 Q4. Normalize B=(0,0), D=(s,0), C=(3s,0), A=(u,v), s>0. AB=AD=CD=2s. F,E midpoints of AB,AC.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3 -/
theorem isosceles (s u v : ℝ) (hs : 0<s)
    (hab : u^2+v^2=(2*s)^2) (had : (u-s)^2+v^2=(2*s)^2) :
    (u/2-s)^2+(v/2)^2=((u+3*s)/2-s)^2+(v/2)^2 := by
  have h : s*(2*u-s)=0 := by nlinarith only [hab,had]
  have hu : 2*u-s=0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hs)
  have hu' : u=s/2 := by linarith
  rw [hu']; ring
#print axioms isosceles
end LeanMathProofs.Range1351_1400.N1355
