import Mathlib
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range1501_1550.N1540

def peak (a b c : ℕ) : ℕ := 10001*a+1010*b+100*c

theorem peak_multiple15 (a b c : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c<10) :
    15 ∣ peak a b c ↔ (a=5 ∧ b=6 ∧ c=8) ∨ (a=5 ∧ b=7 ∧ c=9) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold peak
  have ha9 : a < 10 := by omega
  have hb9 : b < 10 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
#print axioms peak_multiple15

end LeanMathProofs.Range1501_1550.N1540
