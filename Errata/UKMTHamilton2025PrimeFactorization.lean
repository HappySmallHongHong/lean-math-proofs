import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
namespace UKMTHamilton2025PrimeFactorization
/-! Independent local correction to the printed parenthetical on p.5,
https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Solutions.pdf#page=5
The main PIN conclusion remains valid. -/
theorem actual_factors : 9085=5*23*79 ∧ 1817=23*79 := by decide
theorem prime_components : Nat.Prime 5 ∧ Nat.Prime 23 ∧ Nat.Prime 79 := by norm_num
theorem composite_1817 : ¬Nat.Prime 1817 := by norm_num
theorem valid_small_factor (k : ℕ) (hk : 2≤k) (hk' : k≤9) :
    k∣9085 ↔ k=5 := by interval_cases k <;> decide
#print axioms actual_factors
#print axioms prime_components
#print axioms composite_1817
#print axioms valid_small_factor
end UKMTHamilton2025PrimeFactorization
