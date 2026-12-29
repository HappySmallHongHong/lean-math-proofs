import Mathlib.Tactic
/-! CMS COMC 2024 B1, official p.4.
https://cms.math.ca/wp-content/uploads/2025/01/COMC2024-official-solutions.pdf#page=4
Sum of the first n positive factorials, remainder mod 8. -/
namespace LeanMathProofs.Range0951_1000.N0989
open Finset
open scoped BigOperators
def S (n : ℕ) := ∑ i∈range n,(i+1).factorial
theorem large_factorial (n : ℕ) (hn : 4≤n) : 8 ∣ n.factorial := by
  exact dvd_trans (by decide : 8 ∣ (4:ℕ).factorial) (Nat.factorial_dvd_factorial hn)
theorem remainder (n : ℕ) (hn : 3≤n) : S n %8=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=2
    · subst n; decide
    · have hn' : 3≤n := by omega
      have hd := Nat.dvd_iff_mod_eq_zero.mp (large_factorial (n+1) (by omega))
      unfold S at *
      rw [sum_range_succ,Nat.add_mod,ih hn',hd]
theorem answer : S 2024%8=1 := remainder _ (by decide)
#print axioms remainder
#print axioms answer
end LeanMathProofs.Range0951_1000.N0989
