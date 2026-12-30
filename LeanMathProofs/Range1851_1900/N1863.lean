import Mathlib
/-! INTEGERS26A A6 Lemma1 proof pp4–5. Exact intermediate partial-fraction denominator decomposition and full first summand harmonic increment expansion, not infinite series or full final combined equation. -/
namespace LeanMathProofs.Range1851_1900.N1863
theorem denominator (k : ℚ) (hk : 0<k) :
    1/(k*(k+1)*(k+2)*(k+3)) =
      1/(6*k)-1/(2*(k+1))+1/(2*(k+2))-1/(6*(k+3)) := by
  field_simp [ne_of_gt hk,show k+1≠0 by positivity,show k+2≠0 by positivity,show k+3≠0 by positivity]
  ring
theorem first_summand (k H : ℚ) (hk : 0<k) :
    H*(H+1/(k+1))*(H+1/(k+1)+1/(k+2))*(H+1/(k+1)+1/(k+2)+1/(k+3))/(6*k) =
    H^4/(6*k)+H^3/(2*k*(k+1))+H^3/(3*k*(k+2))+H^3/(6*k*(k+3))
    +H^2/(2*k*(k+1)^2)+H^2/(6*k*(k+2)^2)
    +2*H^2/(3*k*(k+1)*(k+2))+H^2/(3*k*(k+1)*(k+3))+H^2/(6*k*(k+2)*(k+3))
    +H/(6*k*(k+1)^3)+H/(6*k*(k+1)*(k+2)^2)+H/(3*k*(k+1)^2*(k+2))
    +H/(6*k*(k+1)^2*(k+3))+H/(6*k*(k+1)*(k+2)*(k+3)) := by
  field_simp [ne_of_gt hk,show k+1≠0 by positivity,show k+2≠0 by positivity,show k+3≠0 by positivity]
  ring
#print axioms LeanMathProofs.Range1851_1900.N1863.denominator
#print axioms LeanMathProofs.Range1851_1900.N1863.first_summand
end LeanMathProofs.Range1851_1900.N1863
