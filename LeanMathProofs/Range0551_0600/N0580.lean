import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0580
set_option exponentiation.threshold 100000

def tower : ℕ → ℕ
  | 0 => 2
  | n+1 => 2^(tower n)

theorem first (n : ℕ) (hn : n<4) : tower n≤1000^1000 := by
  have hsmall : tower n≤65536 := by
    interval_cases n <;> decide +kernel
  have h1 : 65536≤1000^2 := by decide
  have h2 : 1000^2≤1000^1000 := Nat.pow_le_pow_right (by decide) (by decide)
  exact hsmall.trans (h1.trans h2)

theorem fifth : 1000^1000<tower 4 := by
  have h4 : tower 4=2^65536 := rfl
  rw [h4]
  calc
    1000^1000 < (2^10)^1000 := Nat.pow_lt_pow_left (by decide) (by decide)
    _ = 2^(10*1000) := by rw [pow_mul]
    _ < 2^65536 := Nat.pow_lt_pow_right (by decide) (by decide)

#print axioms first
#print axioms fifth
end LeanMathProofs.Range0551_0600.N0580
