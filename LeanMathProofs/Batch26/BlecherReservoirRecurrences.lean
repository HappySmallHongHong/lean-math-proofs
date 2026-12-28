import Mathlib
namespace Batch26.BlecherReservoirRecurrences
open scoped BigOperators
def harm (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/((i:ℚ)+1)
-- Algebraic solution of the exact published recurrence Eq. (11), not a
-- mechanization of the combinatorial insertion argument.
theorem width_formula (W : ℕ → ℚ) (h0 : W 1 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → W (n+1) =
      (n+1 : ℚ)*W n + ((n+1).factorial : ℚ)*((n:ℚ)-1)/(n+1)) :
    ∀ n : ℕ, 1 ≤ n → W n = (n.factorial : ℚ)*(1+n-2*harm n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases H : n=0
    · subst n
      norm_num [h0,harm]
    · have hn' : 1 ≤ n := by omega
      rw [hrec n hn',ih hn',Nat.factorial_succ]
      push_cast
      unfold harm
      rw [Finset.sum_range_succ]
      have hnq : (n:ℚ)+1 ≠ 0 := by positivity
      field_simp
      ring
#print axioms width_formula
end Batch26.BlecherReservoirRecurrences
