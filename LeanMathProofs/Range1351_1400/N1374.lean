import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1374
/-! UKMT Hamilton2025 Q4. Four-digit PIN digits 1..9 typed on inverted pad, rotated value =2025+k times original where k>0 (precisely 2025+k*x).
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3 -/
def pin (a b c d : ℕ) := 1000*a+100*b+10*c+d
theorem classify (a b c d k : ℕ)
    (ha : 1≤a ∧ a≤9) (hb : 1≤b ∧ b≤9) (hc : 1≤c ∧ c≤9) (hd : 1≤d ∧ d≤9)
    (hk : 0<k) :
    pin (10-a) (10-b) (10-c) (10-d)=2025+k*pin a b c d ↔
      a=1 ∧ b=8 ∧ c=1 ∧ d=7 ∧ k=4 := by
  have hsum : pin (10-a) (10-b) (10-c) (10-d)+pin a b c d=11110 := by unfold pin; omega
  have hlo : 1111≤pin a b c d := by unfold pin; omega
  constructor
  · intro h
    have hprod : (k+1)*pin a b c d=9085 := by rw [Nat.add_mul,one_mul]; omega
    have hmul : (k+1)*1111≤(k+1)*pin a b c d := Nat.mul_le_mul_left _ hlo
    rw [hprod] at hmul
    have hbound : k≤7 := by omega
    interval_cases k <;> simp_all [pin] <;> omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    decide
#print axioms classify
end LeanMathProofs.Range1351_1400.N1374
