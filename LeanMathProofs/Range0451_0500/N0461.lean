import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0461
open scoped BigOperators

def outcomes : Finset (ℕ×ℕ) := Finset.Icc 1 9 ×ˢ Finset.Icc 1 9

def favorable : Finset (ℕ×ℕ) := outcomes.filter (fun p => (45-p.1)%4=(45-p.2)%4)

theorem remaining_sum (a : ℕ) (ha : a∈Finset.Icc 1 9) :
    (∑ k ∈ (Finset.Icc 1 9).erase a, k) = 45-a := by
  have h := Finset.sum_erase_add _ (fun k : ℕ => k) ha
  have ht : (∑ k ∈ Finset.Icc 1 9, k) = 45 := by decide +kernel
  change (∑ k ∈ (Finset.Icc 1 9).erase a, k) + a = (∑ k ∈ Finset.Icc 1 9, k) at h
  omega

theorem counts : outcomes.card=81 ∧ favorable.card=21 := by decide +kernel

theorem probability : (favorable.card:ℚ)/outcomes.card = 7/27 := by
  rw [counts.1,counts.2]; norm_num

#print axioms remaining_sum
#print axioms counts
#print axioms probability
end LeanMathProofs.Range0451_0500.N0461
