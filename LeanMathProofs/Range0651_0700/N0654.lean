import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018FermatContest.pdf#page=4
Q22. Line y=3kx+4k² intersects y=x² at abscissas −k and 4k (k>0).
Triangle with origin has twice area absolute determinant of the two
intersection coordinates. Solve area80 and slope3k. -/
namespace LeanMathProofs.Range0651_0700.N0654
theorem roots (k x : ℝ) : x^2=3*k*x+4*k^2 ↔ x=-k ∨ x=4*k := by
  constructor
  · intro h
    have hz : (x+k)*(x-4*k)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with H|H
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|rfl) <;> ring
def twiceArea (k : ℝ) : ℝ := |(-k)*(4*k)^2-(4*k)*(-k)^2|
theorem area_iff (k : ℝ) (hk : 0<k) : twiceArea k=160 ↔ k=2 := by
  unfold twiceArea
  have hneg : (-k)*(4*k)^2-(4*k)*(-k)^2≤0 := by nlinarith [mul_nonneg hk.le (sq_nonneg k)]
  rw [abs_of_nonpos hneg]
  constructor
  · intro h
    have hcube : k^3=8 := by nlinarith
    have hf : (k-2)*(k^2+2*k+4)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with H|H
    · linarith
    · nlinarith [sq_nonneg k]
  · rintro rfl
    norm_num
theorem slope (k : ℝ) (hk : 0<k) (h : twiceArea k=160) : 3*k=6 := by rw [(area_iff k hk).mp h]; norm_num
#print axioms roots
#print axioms area_iff
#print axioms slope
end LeanMathProofs.Range0651_0700.N0654
