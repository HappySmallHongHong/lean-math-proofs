import Mathlib
/-! Stanić DML17 70–74 Theorem2.1 p71, local four-cell missing hypothesis. For scalar blocks [1,1,1,-1], B²=2I while adjacent product nonzero due to colliding ±2 positions. No assertion about other sections. -/
namespace LeanMathProofs.Corrections.C0068
open Matrix
def B : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,0,-1;1,0,1,0;0,1,0,1;-1,0,1,0]
theorem square : B*B=(2:ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide
theorem adjacent_nonzero : (B 0 1)*(B 1 2)≠0 := by decide
theorem collision_cancellation :
    B 0 1*B 1 2+B 0 3*B 3 2=0 := by decide
#print axioms LeanMathProofs.Corrections.C0068.square
#print axioms LeanMathProofs.Corrections.C0068.adjacent_nonzero
#print axioms LeanMathProofs.Corrections.C0068.collision_cancellation
end LeanMathProofs.Corrections.C0068
