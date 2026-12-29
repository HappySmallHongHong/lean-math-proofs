import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1225
/-! CMS COMC 1996 A7. Put B=(0,0), D=(20,0), C=(36,0), A=(x,y).
AB=AD since D is on the circle centered at A; angle BAC is right.
Dist squared to C is AC². -/
theorem squared_length (x y : ℝ)
    (circle : x^2+y^2=(x-20)^2+y^2)
    (right : (-x)*(36-x)+y^2=0) :
    (36-x)^2+y^2=936 := by
  have hx : x=10 := by nlinarith [circle]
  subst x
  nlinarith [right]
#print axioms squared_length
end LeanMathProofs.Range1201_1250.N1225
