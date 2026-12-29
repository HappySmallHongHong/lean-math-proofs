import Mathlib
namespace LeanMathProofs.Range1451_1500.N1465
open scoped BigOperators
-- Arithmetic double-count underlying Prop2.1 p10: for increasing
-- height pairs, sum of smaller heights. Actual labeled pairs on Finset.
theorem one_to_n_sum (n : ℕ) :
    2*(∑ i ∈ Finset.range n,(i+1:ℤ))=(n:ℤ)*((n:ℤ)+1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

theorem triangular_pair_min (n : ℕ) :
    6 * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, (i+1 : ℤ)) =
      (n:ℤ)*((n:ℤ)-1)*((n:ℤ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have H := one_to_n_sum n
    linarith
-- Count each adjacent ordered pair of distinct heights. Every pair
-- appears (n-2)! times per position, and there are n-1 positions.
theorem horizontal_total_formula (n : ℕ) :
    3*(2*((n:ℤ)+1)*(n.factorial:ℤ)*
      (∑ j ∈ Finset.range (n+2), ∑ i ∈ Finset.range j,(i+1:ℤ))) =
      ((n:ℤ)+1)*((n+3).factorial:ℤ) := by
  have h := triangular_pair_min (n+2)
  push_cast at h
  rw [show n+3 = (n+2)+1 by omega, Nat.factorial_succ,
      Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  linear_combination ((n:ℤ)+1)*(n.factorial:ℤ)*h
#print axioms triangular_pair_min
#print axioms horizontal_total_formula
#print axioms one_to_n_sum
end LeanMathProofs.Range1451_1500.N1465
