import Mathlib.Tactic
/-! CMS COMC 2009 A2, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2009-exam-en.pdf#page=2 -/
namespace LeanMathProofs.Range1101_1150.N1115
theorem classification (a b c:ℕ) :
    3*10^a+5*10^b+7*10^c=5073 ↔ a=0 ∧ b=3 ∧ c=1 := by
  constructor
  · intro h
    have ha : a≤3 := by
      by_contra! hh
      have hp : 10^4≤10^a := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hb : b≤3 := by
      by_contra! hh
      have hp : 10^4≤10^b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hc : c≤3 := by
      by_contra! hh
      have hp : 10^4≤10^c := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *
  · rintro ⟨rfl,rfl,rfl⟩
    decide
theorem answer (a b c:ℕ) (h:3*10^a+5*10^b+7*10^c=5073) : a+b+c=4 := by
  obtain ⟨rfl,rfl,rfl⟩ := (classification a b c).mp h
  decide
#print axioms classification
#print axioms answer
end LeanMathProofs.Range1101_1150.N1115
