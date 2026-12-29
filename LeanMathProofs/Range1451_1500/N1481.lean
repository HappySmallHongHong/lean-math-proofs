import Mathlib

namespace LeanMathProofs.Range1451_1500.N1481

-- B=(0,0), C=(0,-24), A=(9,0), D=(18,-24).
-- t and s parameterize E from B to D and from A to C respectively.
theorem diagonals (x y t s : ℝ)
    (hb1 : x=18*t) (hb2 : y= -24*t)
    (ha1 : x=9*(1-s)) (ha2 : y= -24*s) :
    t=1/3 ∧ s=1/3 ∧ x=6 ∧ y= -8 ∧ (1-t)=2*t := by
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
theorem areas (x y t s : ℝ)
    (hb1 : x=18*t) (hb2 : y= -24*t)
    (ha1 : x=9*(1-s)) (ha2 : y= -24*s) :
    (9+18)*24/2= (324:ℝ) ∧
    18*(y+24)/2=144 ∧
    ((18-x)*(0-y)-(9-x)*(-24-y))/2=72 := by
  obtain ⟨_,_,rfl,rfl,_⟩ := diagonals x y t s hb1 hb2 ha1 ha2
  norm_num

#print axioms diagonals
#print axioms areas

end LeanMathProofs.Range1451_1500.N1481
