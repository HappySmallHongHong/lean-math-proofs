import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1232
/-! CMS COMC 1997 B3. O=(0,0), P=(0,a), Q=(b,0), with positive a,b.
A quarter-turn of Q-P gives side vector (a,b). Thus S=(a,a+b),
the common leg length L=2a+b. Area(square)=a²+b² and Area(triangle)=L²/2. -/
theorem ratio (a b leg : ℝ) (hb : 0<b) (hyp : leg=2*a+b)
    (area : a^2+b^2=leg^2/5) :
    a/b=2 := by
  rw [hyp] at area
  have h : (a-2*b)^2=0 := by nlinarith
  have he : a-2*b=0 := by exact pow_eq_zero h
  apply (div_eq_iff hb.ne').2
  linarith
#print axioms ratio
end LeanMathProofs.Range1201_1250.N1232
