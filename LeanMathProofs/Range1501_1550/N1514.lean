import Mathlib
namespace LeanMathProofs.Range1501_1550.N1514
open scoped BigOperators
def qint (q : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n,q^i
theorem qint_succ (q : ℤ) (n : ℕ) : qint q (n+1) = 1+q*qint q n := by
  unfold qint
  rw [Finset.sum_range_succ']
  simp only [pow_zero,pow_succ',Finset.mul_sum]
  ring
-- The exact finite identity Eq.7 in Thm2.1 proof, from the stated
-- q-derangement recurrence (not the subsequent infinite-series floor result).
theorem finite_sum (q : ℤ) (d : ℕ → ℤ) (h1 : d 1 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → d (n+1) = qint q (n+1)*d n + (-1)^(n+1)) :
    ∀ n : ℕ, 1 ≤ n →
      2*d n = 1+(-1)^n + 2*q*(∑ i ∈ Finset.range (n-1), qint q (i+1)*d (i+1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n=0
    · subst n
      norm_num [h1]
    · have hn1 : 1 ≤ n := by omega
      rw [hrec n hn1,qint_succ]
      have h := ih hn1
      have hnsub : n = n-1+1 := by omega
      simp only [Nat.add_sub_cancel, pow_succ]
      conv_rhs => rw [hnsub,Finset.sum_range_succ]
      rw [← hnsub]
      linarith
#print axioms qint_succ
#print axioms finite_sum
end LeanMathProofs.Range1501_1550.N1514
