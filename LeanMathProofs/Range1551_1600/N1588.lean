import Mathlib

namespace LeanMathProofs.Range1551_1600.N1588

/-- Multiplication and integrality of a quotient of integer powers. -/
theorem quotient_integral (a b c : ℕ) : 3^c ∣ 3^a * 3^b ↔ c ≤ a+b := by
  rw [← pow_add]
  exact Nat.pow_dvd_pow_iff_le_right (by decide)

def valid (a b c : Fin 8) : Bool :=
  let x := a.val+1
  let y := b.val+1
  let z := c.val+1
  decide (x≤y ∧ y≤z ∧ z≤x+y ∧ y≤x+z ∧ x≤y+z)

theorem count : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
    if valid a b c then (1:ℕ) else 0) = 86 := by decide

#print axioms quotient_integral
#print axioms count

end LeanMathProofs.Range1551_1600.N1588
