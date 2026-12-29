import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1240
/-! CMS COMC 1999 B3. Put B=(0,0), P=(t,0), Q=(2t,0), C=(3t,0).
Right angle at A=(x,y) means x²+y²=3tx. AP=3 and AQ=4 give
the squared distances. All three squared side lengths are determined. -/
theorem squared_sides (t x y : ℝ)
    (rt : x^2+y^2=3*t*x)
    (ap : (x-t)^2+y^2=9)
    (aq : (x-2*t)^2+y^2=16) :
    x^2+y^2=12 ∧ (x-3*t)^2+y^2=33 ∧ (3*t)^2=45 := by
  have h₁ : t*x+t^2=9 := by nlinarith only [rt,ap]
  have h₂ : -t*x+4*t^2=16 := by nlinarith only [rt,aq]
  have ht : t^2=5 := by linarith
  have htx : t*x=4 := by linarith
  constructor
  · linarith
  constructor <;> nlinarith only [rt,ht,htx]
#print axioms squared_sides
end LeanMathProofs.Range1201_1250.N1240
