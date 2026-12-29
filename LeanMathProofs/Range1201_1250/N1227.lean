import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1227
/-! CMS COMC 1996 B1. Original AP terms x,x+11,x+22.
Transformed terms x-6,x+10,2(x+22) form a GP with ratio r. -/
theorem classify (x r : ℝ) :
    ((x-6)*r=x+10 ∧ (x+10)*r=2*(x+22)) ↔
    (x=14 ∧ r=3) ∨ (x= -26 ∧ r=1/2) := by
  constructor
  · rintro ⟨h1,h2⟩
    have heq : (x+10)^2=(x-6)*2*(x+22) := calc
      _ = (x+10)*((x-6)*r) := by rw [h1]; ring
      _ = (x-6)*((x+10)*r) := by ring
      _ = _ := by rw [h2]; ring
    have hf : (x-14)*(x+26)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hf|hf
    · left
      have hx : x=14 := by linarith
      subst x
      constructor <;> linarith
    · right
      have hx : x= -26 := by linarith
      subst x
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms classify
end LeanMathProofs.Range1201_1250.N1227
