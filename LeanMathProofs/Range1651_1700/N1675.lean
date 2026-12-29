import Mathlib
namespace LeanMathProofs.Range1651_1700.N1675
/- Pirzada et al., EJGTA 14(1), Theorem 3.1 n=a+b+c branch.
Exact characteristic determinant of the three-block equitable
quotient; no spectrum multiplicity or graph existence assertion. -/
open Matrix

def quotient3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a-1,-b,-c; -a,b-1,-c; -a,-b,c-1]

theorem quotient3_charpoly (a b c x : ℝ) :
    Matrix.det (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - quotient3 a b c) =
      x^3-(a+b+c-3)*x^2+(3-2*(a+b+c))*x-(a+b+c)+1+4*a*b*c := by
  rw [Matrix.det_fin_three]
  simp [quotient3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

#print axioms quotient3_charpoly
end LeanMathProofs.Range1651_1700.N1675
