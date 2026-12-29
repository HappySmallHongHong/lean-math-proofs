import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1352
/-! UKMT Cayley2025 Q5. Three-digit PIN uses only digits 1..9. Rotated nine-key pad maps every digit d to 10−d. New integer is positive integral multiple k of original.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3 -/
def pin (a b c : ℕ) := 100*a+10*b+c
theorem classify (a b c : ℕ) (ha : 1≤a ∧ a≤9) (hb : 1≤b ∧ b≤9)
    (hc : 1≤c ∧ c≤9) :
    (∃ k : ℕ, 0<k ∧ pin (10-a) (10-b) (10-c)=k*pin a b c) ↔
      pin a b c=111 ∨ pin a b c=185 ∨ pin a b c=222 ∨ pin a b c=555 := by
  have hsum : pin (10-a) (10-b) (10-c)+pin a b c=1110 := by unfold pin; omega
  have hlo : 111≤pin a b c := by unfold pin; omega
  constructor
  · rintro ⟨k,hk,h⟩
    have hprod : (k+1)*pin a b c=1110 := by rw [Nat.add_mul,one_mul,←h]; exact hsum
    have hmul : (k+1)*111 ≤ (k+1)*pin a b c := Nat.mul_le_mul_left _ hlo
    rw [hprod] at hmul
    have hbound : k≤9 := by omega
    interval_cases k <;> simp_all [pin] <;> omega
  · intro h
    rcases h with h|h|h|h
    · exact ⟨9,by decide,by omega⟩
    · exact ⟨5,by decide,by omega⟩
    · exact ⟨4,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
#print axioms classify
end LeanMathProofs.Range1351_1400.N1352
