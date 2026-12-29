import Mathlib
namespace LeanMathProofs.Range1651_1700.N1676
/- Pirzada et al., EJGTA 14(1), Theorem 3.2: net Laplacian on
block-constant vectors. With s=a+b+c and n=s+d, the quotient has
two independent eigenvectors at n−2s, one constant eigenvector
at zero, one at n. Exact multiplication; multiplicity not inferred. -/
open Matrix

def netQ (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d-b-c,b,c,-d; a,d-a-c,c,-d; a,b,d-a-b,-d; -a,-b,-c,a+b+c]

theorem constant_zero (a b c d : ℝ) :
    (netQ a b c d).mulVec ![1,1,1,1] = ![0,0,0,0] := by
  ext i
  fin_cases i <;> simp [netQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem contrast_eigenvectors (a b c d : ℝ) :
    (netQ a b c d).mulVec ![b,-a,0,0] = (d-a-b-c) • ![b,-a,0,0] ∧
    (netQ a b c d).mulVec ![c,0,-a,0] = (d-a-b-c) • ![c,0,-a,0] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [netQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem outer_block_eigenvector (a b c d : ℝ) :
    (netQ a b c d).mulVec ![d,d,d,-(a+b+c)] =
      (a+b+c+d) • ![d,d,d,-(a+b+c)] := by
  ext i
  fin_cases i <;> simp [netQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

#print axioms constant_zero
#print axioms contrast_eigenvectors
#print axioms outer_block_eigenvector
end LeanMathProofs.Range1651_1700.N1676
