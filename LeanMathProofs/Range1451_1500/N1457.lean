import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators

namespace LeanMathProofs.Range1451_1500.N1457
/-! UKMT Junior Mathematical Olympiad 2025 Q6. Sum of positive divisors of n, with n>2025; find the first odd divisor sum.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=3 -/
def sigma (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), if k∣n then k else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finite_window : ∀ k : Fin 22, sigma (2026+k.val)%2=0 := by decide
theorem lower (n : ℕ) (hn : 2025<n) (h : sigma n%2=1) : 2048≤n := by
  by_contra! he
  let k : Fin 22 := ⟨n-2026,by omega⟩
  have hh := finite_window k
  have hk : 2026+k.val=n := by dsimp [k]; omega
  rw [hk] at hh
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem attained : sigma 2048=4095 ∧ sigma 2048%2=1 := by decide
#print axioms finite_window
#print axioms lower
#print axioms attained
end LeanMathProofs.Range1451_1500.N1457
