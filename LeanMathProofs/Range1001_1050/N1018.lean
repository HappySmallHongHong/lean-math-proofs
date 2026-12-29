import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! CEMC 2011 Hypatia Q2(d). The exact qualifying two-digit numbers
exclude digits 0/9 and multiples of 11. -/
namespace LeanMathProofs.Range1001_1050.N1018
open Finset

def qualifying : Finset ℕ :=
  (Icc 10 99).filter (fun n => 1 ≤ n/10 ∧ n/10 ≤ 8 ∧
    1 ≤ n%10 ∧ n%10 ≤ 8 ∧ ¬ 11 ∣ n)

theorem membership (n : ℕ) :
    n ∈ qualifying ↔ 10 ≤ n ∧ n ≤ 99 ∧ 1 ≤ n/10 ∧ n/10 ≤ 8 ∧
      1 ≤ n%10 ∧ n%10 ≤ 8 ∧ ¬ 11 ∣ n := by
  simp [qualifying, and_assoc]

theorem sum_answer : ∑ n ∈ qualifying, n = 2772 := by decide

#print axioms membership
#print axioms sum_answer
end LeanMathProofs.Range1001_1050.N1018
