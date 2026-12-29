import Mathlib.Tactic
/-! CMS COMC 2010 A8, official solutions pp.7–8.
https://cms.math.ca/wp-content/uploads/2024/06/comc2010-official-solutions-en.pdf#page=7
Complete set of real solutions of the sextic equation. -/
namespace LeanMathProofs.Range1001_1050.N1046
theorem classification (x:ℝ) :
    (x^2+3*x+2)*(x^2-2*x-1)*(x^2-7*x+12)+24=0 ↔
    x=0 ∨ x=2 ∨ x=1+Real.sqrt 6 ∨ x=1-Real.sqrt 6 ∨
    x=1+2*Real.sqrt 2 ∨ x=1-2*Real.sqrt 2 := by
  have h6 : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hf : (x^2+3*x+2)*(x^2-2*x-1)*(x^2-7*x+12)+24 =
    (x*(x-2))*((x-1)^2-6)*((x-1)^2-8) := by ring
  rw [hf,mul_eq_zero,mul_eq_zero,mul_eq_zero]
  constructor
  · rintro (((h|h)|h)|h)
    · exact Or.inl h
    · right; left; linarith
    · have h' : (x-1-Real.sqrt 6)*(x-1+Real.sqrt 6)=0 := by nlinarith
      rcases mul_eq_zero.mp h' with h'|h'
      · right; right; left; linarith
      · right; right; right; left; linarith
    · have h' : (x-1-2*Real.sqrt 2)*(x-1+2*Real.sqrt 2)=0 := by nlinarith
      rcases mul_eq_zero.mp h' with h'|h'
      · right; right; right; right; left; linarith
      · right; right; right; right; right; linarith
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (by norm_num)))
    · exact Or.inl (Or.inr (by nlinarith))
    · exact Or.inl (Or.inr (by nlinarith))
    · exact Or.inr (by nlinarith)
    · exact Or.inr (by nlinarith)
#print axioms classification
end LeanMathProofs.Range1001_1050.N1046
