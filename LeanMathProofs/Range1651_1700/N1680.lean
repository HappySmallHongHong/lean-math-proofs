import Mathlib
namespace LeanMathProofs.Range1651_1700.N1680
/- Pirzada et al., EJGTA 14(1), Theorem 3.1 n≠a+b+c branch.
Exact four-block quotient characteristic determinant and coefficient
formula as printed (includes −4b²c in both coefficients). -/
open Matrix

def quotient4 (a b c n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := n-a-b-c
  !![a-1,-b,-c,d; -a,b-1,-c,d; -a,-b,c-1,d; a,b,c,d-1]

def coeff1 (a b c n : ℝ) : ℝ :=
  -4*a^2*b-4*a^2*c-4*b^2*a-8*a*b*c-4*c^2*a-4*b^2*c-4*c^2*b+
    4*a*b*n+4*a*c*n+4*b*c*n+4-3*n

def coeff0 (a b c n : ℝ) : ℝ :=
  1-n-4*a^2*b-4*a^2*c-4*b^2*a-8*a*b*c-4*c^2*a-4*b^2*c-4*c^2*b+
    4*a*b*n+4*a*c*n+4*b*c*n+16*b*c*a^2+16*a*c*b^2+16*a*b*c^2-16*a*b*c*n

theorem quotient4_charpoly (a b c n x : ℝ) :
    Matrix.det (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - quotient4 a b c n) =
      x^4+(4-n)*x^3+(6-3*n)*x^2+coeff1 a b c n*x+coeff0 a b c n := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    quotient4, coeff1, coeff0, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

#print axioms quotient4_charpoly
end LeanMathProofs.Range1651_1700.N1680
