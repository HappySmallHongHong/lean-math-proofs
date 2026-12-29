import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0530
open scoped BigOperators

def lower (c : ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (c-(i:ℤ)-1)^2

def upper (c : ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (c+(i:ℤ)+1)^2

theorem difference (c : ℤ) (m : ℕ) :
    upper c m-lower c m=2*c*(m:ℤ)*(m+1) := by
  induction m with
  | zero => simp [upper,lower]
  | succ m ih =>
    unfold upper lower at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem balanced_squares (c : ℤ) (m : ℕ) (_hm : 1≤m) (hc : (m:ℤ)<c) :
    c^2+lower c m=upper c m ↔ c=2*(m:ℤ)*(m+1) := by
  have hp : c≠0 := by omega
  have h := difference c m
  constructor
  · intro hb
    have hf : c*(c-2*(m:ℤ)*(m+1))=0 := by linear_combination hb+h
    have hzero := (mul_eq_zero.mp hf).resolve_left hp
    linarith
  · intro hb
    have h' : c^2=2*c*(m:ℤ)*(m+1) := by linear_combination c*hb
    linarith

#print axioms difference
#print axioms balanced_squares
end LeanMathProofs.Range0501_0550.N0530
