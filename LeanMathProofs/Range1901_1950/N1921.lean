import Mathlib
/-! DML14 (2024) Theorem2.1 pp52–53, pendant clique distance quotient. Actual 3-block quotient polynomial and finite distance-matrix witness, no full spectral classification. -/
namespace LeanMathProofs.Range1901_1950.N1921
open Matrix
def Q (n r : ℚ) : Matrix (Fin 3) (Fin 3) ℚ := !![0,n-r-1,r;1,n-r-2,2*r;1,2*n-2*r-2,2*r-2]
theorem polynomial (n r x : ℚ) : Matrix.det (x • (1 : Matrix (Fin 3) (Fin 3) ℚ) - Q n r) = x^3-(n+r-4)*x^2-(2*n*r+3*n-2*r^2-2*r-5)*x+(r^2+2*r+2-n*r-2*n) := by
 simp [Q, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]; ring
def D : Matrix (Fin 5) (Fin 5) ℚ := !![0,1,1,1,1;1,0,1,2,2;1,1,0,2,2;1,2,2,0,2;1,2,2,2,0]
def E : Matrix (Fin 5) (Fin 3) ℚ := !![1,0,0;0,1,0;0,1,0;0,0,1;0,0,1]
theorem block_bridge : D*E=E*Q 5 2 := by
 ext i j; fin_cases i <;> fin_cases j <;> norm_num [D,E,Q,Matrix.mul_apply,Fin.sum_univ_succ]
theorem orthogonal_witness : D.mulVec ![0,1,-1,0,0]=(-1:ℚ) • ![0,1,-1,0,0] ∧ D.mulVec ![0,0,0,1,-1]=(-2:ℚ) • ![0,0,0,1,-1] := by
 constructor <;> ext i <;> fin_cases i <;> norm_num [D,Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
#print axioms LeanMathProofs.Range1901_1950.N1921.polynomial
#print axioms LeanMathProofs.Range1901_1950.N1921.block_bridge
#print axioms LeanMathProofs.Range1901_1950.N1921.orthogonal_witness
end LeanMathProofs.Range1901_1950.N1921
