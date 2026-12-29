import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1433

def prioritySq (p n : ℝ) := p^2/(n*(n+1))

 theorem priority_comparison (p q n m : ℝ) (hn : 0 < n) (hm : 0 < m) : prioritySq p n < prioritySq q m ↔ p^2*m*(m+1) < q^2*n*(n+1) := by
  unfold prioritySq
  rw [div_lt_div_iff₀ (by positivity : 0 < n*(n+1)) (by positivity : 0 < m*(m+1))]
  constructor <;> intro h <;> nlinarith only [h]

 theorem strict_priority_decay (p n : ℝ) (hp : 0 < p) (hn : 0 < n) : prioritySq p (n+1) < prioritySq p n := by
  unfold prioritySq
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h : 0 < p^2*(2*n+2) := by positivity
  nlinarith [h]

 theorem seat_reversal_witness : prioritySq 100 2 > prioritySq 80 2 ∧ prioritySq 100 3 < prioritySq 80 2 := by
  norm_num [prioritySq]

#print axioms priority_comparison
#print axioms strict_priority_decay
#print axioms seat_reversal_witness

end LeanMathProofs.Range1401_1450.N1433
