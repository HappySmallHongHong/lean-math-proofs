import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# CJMO 2026, J1: distinct integers and a minimum sum of squares

Source: https://cms.math.ca/wp-content/uploads/2026/04/CJMO2026-solutions.pdf#page=1

The following is a mathematical restatement rather than a reproduction of the original prose:
Among triples of pairwise distinct positive integers with sum 29, the minimum of the
sum of their squares is 285.

The proof bounds the deviations from 10 under a hypothetical strictly smaller value.
Every deviation then lies between -2 and 2. The remaining small case split uses
Lean's integer arithmetic tactics, and a concrete triple attains the bound.
-/
namespace LeanMathProofs.Range0001_0050.N0008

def Admissible (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 29

lemma small_deviation (x : ℤ) (h : (x - 10)^2 ≤ 4) : 8 ≤ x ∧ x ≤ 12 := by
  constructor
  · by_contra! hh
    have hmul : 0 ≤ (7 - x) * (13 - x) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · by_contra! hh
    have hmul : 0 ≤ (x - 13) * (x - 7) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem lower_bound (a b c : ℤ) (h : Admissible a b c) :
    285 ≤ a^2 + b^2 + c^2 := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc,hs⟩
  by_contra! hsmall
  have hsum : (a - 10)^2 + (b - 10)^2 + (c - 10)^2 ≤ 4 := by
    have hsmall' : a^2 + b^2 + c^2 ≤ 284 := by omega
    nlinarith
  obtain ⟨ha0,ha1⟩ := small_deviation a (by
    nlinarith [sq_nonneg (b - 10), sq_nonneg (c - 10)])
  obtain ⟨hb0,hb1⟩ := small_deviation b (by
    nlinarith [sq_nonneg (a - 10), sq_nonneg (c - 10)])
  obtain ⟨hc0,hc1⟩ := small_deviation c (by
    nlinarith [sq_nonneg (a - 10), sq_nonneg (b - 10)])
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

theorem solution : (∀ a b c : ℤ, Admissible a b c → 285 ≤ a^2 + b^2 + c^2) ∧
    ∃ a b c : ℤ, Admissible a b c ∧ a^2 + b^2 + c^2 = 285 := by
  refine ⟨lower_bound, 8, 10, 11, ?_⟩
  norm_num [Admissible]

#print axioms solution
end LeanMathProofs.Range0001_0050.N0008
