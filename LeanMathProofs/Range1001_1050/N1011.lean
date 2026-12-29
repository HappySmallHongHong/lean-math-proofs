import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Earthly 12, p11. https://www.wfnmc.org/Journal%202012%202.pdf#page=15
A single round-robin soccer competition, scoring 3 for a win, 1 for a draw,
0 for a loss. Exactly one-fifth of participating teams receive zero points. -/
namespace LeanMathProofs.Range1001_1050.N1011
open Finset
def score {n : ℕ} (r : Fin n → Fin n → ℕ) (i : Fin n) := ∑ j : Fin n, r i j
def zeros {n : ℕ} (r : Fin n → Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun i => score r i=0
def Legal {n : ℕ} (r : Fin n → Fin n → ℕ) : Prop :=
  (∀ i, r i i=0) ∧ ∀ i j, i≠j →
    (r i j=3 ∧ r j i=0) ∨ (r i j=1 ∧ r j i=1) ∨ (r i j=0 ∧ r j i=3)
theorem at_most_one {n : ℕ} (r : Fin n → Fin n → ℕ) (hl : Legal r) :
    (zeros r).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hsi : score r i=0 := (Finset.mem_filter.mp hi).2
  have hsj : score r j=0 := (Finset.mem_filter.mp hj).2
  have h1 : r i j ≤ score r i := Finset.single_le_sum (f := r i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : r j i ≤ score r j := Finset.single_le_sum (f := r j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rcases hl.2 i j hne with h|h|h <;> omega
theorem unique {n : ℕ} (hn : 0<n) (r : Fin n → Fin n → ℕ) (hl : Legal r)
    (hz : 5*(zeros r).card=n) : n=5 := by
  have h := at_most_one r hl
  omega
def exampleResult (i j : Fin 5) : ℕ := if i<j then 3 else 0
theorem attained : Legal exampleResult ∧ 5*(zeros exampleResult).card=5 := by
  constructor
  · constructor
    · intro i; simp [exampleResult]
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h|h
      · left; simp [exampleResult,h,not_lt_of_ge h.le]
      · right; right; simp [exampleResult,h,not_lt_of_ge h.le]
  · decide
#print axioms at_most_one
#print axioms unique
#print axioms attained
end LeanMathProofs.Range1001_1050.N1011
