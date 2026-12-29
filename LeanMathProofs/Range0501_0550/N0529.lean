import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0529

theorem solution (s e t a : ℕ)
    (hs : s<10) (he : e<s) (ht : t<e) (ha : 0<a ∧ a<t) :
    (1000*s+100*e+10*t+a) =
      (1000*a+100*t+10*e+s)+(1000*e+100*a+10*s+t) ↔
      s=7 ∧ e=6 ∧ t=4 ∧ a=1 := by
  constructor
  · intro h
    have he' : e<10 := by omega
    interval_cases s <;> interval_cases e <;> omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide

#print axioms solution
end LeanMathProofs.Range0501_0550.N0529
