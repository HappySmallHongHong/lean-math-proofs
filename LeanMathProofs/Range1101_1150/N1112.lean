import Mathlib.Tactic
/-! CMS COMC 2007 A7, exam p.3.
https://cms.math.ca/wp-content/uploads/2024/06/comc2007-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1101_1150.N1112
theorem classification (x y z:ℝ) :
    (x*y=z^2 ∧ x+y+z=7 ∧ x^2+y^2+z^2=133) ↔
    (x=4 ∧ y=9 ∧ z= -6) ∨ (x=9 ∧ y=4 ∧ z= -6) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    have hz : z= -6 := by
      nlinarith [congrArg (fun t:ℝ=>t^2) h2,congrArg (fun t:ℝ=>z*t) h2]
    subst z
    have hp : (x-4)*(x-9)=0 := by nlinarith [congrArg (fun t:ℝ=>x*t) h2]
    rcases mul_eq_zero.mp hp with h|h
    · left; exact ⟨by linarith,by linarith,rfl⟩
    · right; exact ⟨by linarith,by linarith,rfl⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num
#print axioms classification
end LeanMathProofs.Range1101_1150.N1112
