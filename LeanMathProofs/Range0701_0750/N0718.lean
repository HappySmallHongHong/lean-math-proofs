import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
/-! CEMC 2024 Galois Q3(d): ball identities 0..6 are black balls 1..7,
identity 7 is differently colored ball labelled k. Ordered pairs of
different identities are equiprobable, so probability 3/4 means
4 * favorable-count = 3 * total-count. -/
namespace LeanMathProofs.Range0701_0750.N0718
def label (k i : ℕ) : ℕ := if i=7 then k else i+1
def draws : List (ℕ × ℕ) := (List.range 8).flatMap fun i =>
  ((List.range 8).filter fun j => j != i).map fun j => (i,j)
def favorable (k : ℕ) : ℕ :=
  (draws.filter fun p => decide (7≤label k p.1+label k p.2)).length
theorem draws_exact (i j : ℕ) : (i,j)∈draws ↔ i<8 ∧ j<8 ∧ i≠j := by
  simp [draws, and_left_comm, ne_comm, and_comm]
theorem count_draws : draws.length=56 := by decide
theorem answer (k : ℕ) (hk : 1≤k ∧ k≤7) :
    4*favorable k=3*draws.length ↔ k=5 := by
  obtain ⟨hkl,hku⟩ := hk
  interval_cases k <;> decide
#print axioms draws_exact
#print axioms count_draws
#print axioms answer
end LeanMathProofs.Range0701_0750.N0718
