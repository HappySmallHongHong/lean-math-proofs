import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC 2025 Galois Q2(d). Grid rows (a,u+3,c),(d,e,12),(u+2,u-5,u).
All three row, column and both diagonal sums equal magic constant s. -/
namespace LeanMathProofs.Range0701_0750.N0719
def possible (u : ℝ) : Prop := ∃ a c d e s : ℝ,
  a+(u+3)+c=s ∧ d+e+12=s ∧ (u+2)+(u-5)+u=s ∧
  a+d+(u+2)=s ∧ (u+3)+e+(u-5)=s ∧ c+12+u=s ∧
  a+e+u=s ∧ c+e+(u+2)=s
theorem answer (u : ℝ) : possible u ↔ u=11 := by
  constructor
  · rintro ⟨a,c,d,e,s,h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · rintro rfl
    refine ⟨9,7,8,10,30,?_⟩
    norm_num
#print axioms answer
end LeanMathProofs.Range0701_0750.N0719
