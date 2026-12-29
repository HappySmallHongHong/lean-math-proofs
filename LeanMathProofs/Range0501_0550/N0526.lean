import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0526
open scoped BigOperators

def lower (c : ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (c-(i:ℤ)-1)

def upper (c : ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (c+(i:ℤ)+1)

theorem difference (c : ℤ) (m : ℕ) :
    upper c m-lower c m=(m:ℤ)*(m+1) := by
  induction m with
  | zero => simp [upper,lower]
  | succ m ih =>
    unfold upper lower at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    linarith

/-- Consecutive positive integers centered at c, with m below and m above. -/
theorem balance (c : ℤ) (m : ℕ) (_hm : 1≤m) (_hc : (m:ℤ)<c) :
    c+lower c m=upper c m ↔ c=(m:ℤ)*(m+1) := by
  have h := difference c m
  constructor <;> intro h' <;> linarith

#print axioms difference
#print axioms balance
end LeanMathProofs.Range0501_0550.N0526
