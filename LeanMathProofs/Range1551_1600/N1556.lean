import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1556

-- Güngör et al., JIS 29 (2026), theorem 2(ii): odd-index weighted sum.
theorem padovan_odd_weighted (P : ℕ→ℝ) (b c : ℝ) (h₁:P 1=0)
    (hrec:∀ k, P (2*k+3)=b*P (2*k+1)+c*P (2*k)) (k : ℕ) :
    P (2*k+1) = ∑ i ∈ Finset.range k, b^(k-1-i)*c*P (2*i) := by
  induction k with
  | zero => simp [h₁]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : P (2*(k+1)+1) = b*P (2*k+1)+c*P (2*k) := by
      exact hrec k
    rw [h,ih,Finset.mul_sum]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_self,pow_zero,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [show k-i=k-1-i+1 by omega,pow_succ]
    ring

#print axioms padovan_odd_weighted

end LeanMathProofs.Range1551_1600.N1556
