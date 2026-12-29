import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0711
def valid (a b c d e : ℕ) : Prop :=
  a≤1 ∧ b≤3 ∧ c≤3 ∧ d≤3 ∧ e≤5 ∧ 100*a+25*b+10*c+5*d+e=134
theorem bound (a b c d e : ℕ) (h : valid a b c d e) :
    a+b+c+d+e≤9 := by
  obtain ⟨ha,hb,hc,hd,he,hcost⟩ := h
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
theorem solution : (∃ a b c d e : ℕ, valid a b c d e ∧ a+b+c+d+e= 9) ∧
    ∀ a b c d e : ℕ, valid a b c d e → a+b+c+d+e≤9 := by
  exact ⟨⟨1,0,2,2,4,by norm_num [valid],by decide⟩,bound⟩
#print axioms solution
end LeanMathProofs.Range0701_0750.N0711
