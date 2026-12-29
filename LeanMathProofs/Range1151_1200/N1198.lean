import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1151_1200.N1198
/-- Consecutive right triangles share a side with the next hypotenuse, and
E lies on AD. With cos60=1/2 and sin60=√3/2, lengths are encoded below. -/
noncomputable def area (b c d u v w : ℝ) := (b*u+c*v+d*w)/2
theorem solution (b c d u v w : ℝ)
    (hb : 2*b=24) (hc : 2*c=b) (hd : 2*d=c)
    (hu : 2*u=24*Real.sqrt 3) (hv : 2*v=b*Real.sqrt 3)
    (hw : 2*w=c*Real.sqrt 3) :
    area b c d u v w = (189/2)*Real.sqrt 3 := by
  have h1 : b=12 := by linarith
  have h2 : c=6 := by linarith
  have h3 : d=3 := by linarith
  subst b; subst c; subst d
  unfold area
  linarith
#print axioms solution
end LeanMathProofs.Range1151_1200.N1198
