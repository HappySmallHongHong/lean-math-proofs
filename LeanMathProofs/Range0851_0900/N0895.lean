import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Fryer 2017 Q3(c). Intersecting-chord product identities, with
the common chord divided into lengths 3,n,6. All segment lengths positive. -/
namespace LeanMathProofs.Range0851_0900.N0895
theorem answer (m n : ℝ) :
    (0<m ∧ 0<n ∧ m*5=3*(n+6) ∧ n*8=(3+n)*6) ↔ m=9 ∧ n=9 := by
  constructor
  · rintro ⟨_,_,hu,hv⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num
#print axioms answer
end LeanMathProofs.Range0851_0900.N0895
