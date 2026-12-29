import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Hypatia 2021 Q2(d). Line through B=(12,0), D=(2,5)
is x+2y=12. Triangle PAB with A=(0,0) has area 6*|y|. -/
namespace LeanMathProofs.Range0801_0850.N0849
theorem answer (x y : ℝ) :
    (x+2*y=12 ∧ 6*|y|=42) ↔ (x= -2 ∧ y=7) ∨ (x=26 ∧ y= -7) := by
  constructor
  · rintro ⟨hl,ha⟩
    rcases le_or_gt 0 y with hy|hy
    · rw [abs_of_nonneg hy] at ha
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [abs_of_neg hy] at ha
      exact Or.inr ⟨by linarith,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms answer
end LeanMathProofs.Range0801_0850.N0849
