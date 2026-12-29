import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC 2022 Hypatia Q3(d).
The quadratic update f(x)=x²−12x+39 has a nonconstant two-cycle a,b
exactly when f(a)=b, f(b)=a, a≠b. -/
namespace LeanMathProofs.Range0751_0800.N0782
def cycle (a : ℝ) : Prop := ∃ b : ℝ, a≠b ∧ a^2-12*a+39=b ∧ b^2-12*b+39=a

theorem answer (a : ℝ) : cycle a ↔ a=4 ∨ a=7 := by
  constructor
  · rintro ⟨b,hn,h1,h2⟩
    have hfactor : (a-b)*(a+b-11)=0 := by nlinarith
    have hsum : a+b=11 := by
      rcases mul_eq_zero.mp hfactor with h|h
      · exact False.elim (hn (by linarith))
      · linarith
    have hh : (a-4)*(a-7)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl)
    · exact ⟨7,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,by norm_num,by norm_num⟩
#print axioms answer
end LeanMathProofs.Range0751_0800.N0782
