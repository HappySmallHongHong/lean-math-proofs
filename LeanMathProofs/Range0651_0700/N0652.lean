import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2017/2017FermatContest.pdf#page=4
Q19. Intersection (a,y) of x=a and 3x+8y=24, equidistant from axes
iff absolute values equal. Classify both possible intersections. -/
namespace LeanMathProofs.Range0651_0700.N0652
theorem points_iff (a y : ℝ) : 3*a+8*y=24 ∧ |a|=|y| ↔
    (a=24/11 ∧ y=24/11) ∨ (a= -24/5 ∧ y=24/5) := by
  constructor
  · rintro ⟨h,ha⟩
    have hsq : a^2=y^2 := by rw [← sq_abs a,ha,sq_abs]
    have hf : (a-y)*(a+y)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with H|H
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
theorem answer : (24:ℝ)/11-24/5= -144/55 := by norm_num
#print axioms points_iff
#print axioms answer
end LeanMathProofs.Range0651_0700.N0652
