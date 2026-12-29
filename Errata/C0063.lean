import Mathlib
namespace LeanMathProofs.Corrections.C0063
/- Pirzada et al., EJGTA 14(1) (2026), p.248, printed intermediate
principal-minor derivation (not a correction of final Theorem 3.1).
Q's M23 determinant uses subtraction of bc, M34 entry is c, not a,
and M'22's first term is 4a^2c, not 4c^2c. -/
open Matrix

theorem m23_correct (b c : ℝ) :
    Matrix.det (!![b-1,-c;-b,c-1] : Matrix (Fin 2) (Fin 2) ℝ) = 1-b-c := by
  rw [Matrix.det_fin_two_of]
  ring

theorem m23_printed_plus_counterexample :
    Matrix.det (!![(2:ℝ)-1,-3;-2,3-1] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      ((2:ℝ)-1)*(3-1)+2*3 := by
  rw [m23_correct]
  norm_num

theorem m34_correct (a b c n : ℝ) :
    Matrix.det (!![c-1,n-a-b-c;c,n-a-b-c-1] : Matrix (Fin 2) (Fin 2) ℝ) =
      a+b+1-n := by
  rw [Matrix.det_fin_two_of]
  ring

theorem m34_printed_entry_counterexample :
    Matrix.det (!![(3:ℝ)-1,10-1-2-3;1,10-1-2-3-1] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      1+2+1-10 := by
  norm_num [Matrix.det_fin_two_of]

theorem m22_correct (a b c n : ℝ) :
    Matrix.det (!![a-1,-c,n-a-b-c;-a,c-1,n-a-b-c;a,c,n-a-b-c-1] :
      Matrix (Fin 3) (Fin 3) ℝ) =
    4*a^2*c+b*(4*a*c-1)+4*a*c*(c-n)+n-1 := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem m22_printed_term_counterexample :
    Matrix.det (!![(1:ℝ)-1,-3,10-1-2-3;-1,3-1,10-1-2-3;1,3,10-1-2-3-1] :
      Matrix (Fin 3) (Fin 3) ℝ) ≠
      4*3^2*3+2*(4*1*3-1)+4*1*3*(3-10)+10-1 := by
  rw [m22_correct]
  norm_num

#print axioms m23_correct
#print axioms m23_printed_plus_counterexample
#print axioms m34_correct
#print axioms m34_printed_entry_counterexample
#print axioms m22_correct
#print axioms m22_printed_term_counterexample
end LeanMathProofs.Corrections.C0063
