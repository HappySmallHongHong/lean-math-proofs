import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1963
open BigOperators

/-! HMMT Nov 2026 Guts Q32: abstract stochastic weighted branching tokens. No physical model. -/
def count : ℕ→ℚ | 0=>1 | n+1=>3/2*count n
def weight : ℕ→ℚ | 0=>1 | n+1=>weight n/2+count n/(2:ℚ)^(n+1)
theorem local_count (n:ℚ) : n/2+2*n/2=3*n/2 := by ring
theorem local_weight (w n:ℚ) (k:ℕ) : w/2+(2*n/2)/(2:ℚ)^(k+1)=w/2+n/(2:ℚ)^(k+1) := by ring
theorem expected_count (n:ℕ) : count n=(3/2:ℚ)^n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [count,ih,pow_succ];ring
theorem answer : weight 7=2123/8192 := by norm_num [weight,count]
#print axioms local_count
#print axioms local_weight
#print axioms expected_count
#print axioms answer
end LeanMathProofs.Range1951_2000.N1963
