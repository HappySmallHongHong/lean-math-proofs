import Mathlib.Data.Nat.Digits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0582
open scoped BigOperators

def N : ℕ := 1+∑ i ∈ Finset.range 51, (10^(i+1)+1)

def expected : List ℕ := [2,6] ++ List.replicate 50 1

set_option maxRecDepth 10000 in
theorem digit_sum : (Nat.digits 10 N).sum=58 := by
  have hN : N=Nat.ofDigits 10 expected := by decide +kernel
  rw [hN,Nat.digits_ofDigits 10 (by decide)]
  · decide +kernel
  · intro l hl
    simp [expected] at hl
    omega
  · intro h
    have hh : expected.getLast h=1 := by rfl
    omega

#print axioms digit_sum
end LeanMathProofs.Range0551_0600.N0582
