import Mathlib.Tactic
/-! CMS COMC 2024 A4, official p.3.
https://cms.math.ca/wp-content/uploads/2025/01/COMC2024-official-solutions.pdf#page=3
Row n has n consecutive even numbers, indexed from zero; row one starts at 0. -/
namespace LeanMathProofs.Range0951_1000.N0988
open scoped BigOperators
open Finset
def row (n j : ℕ) : ℕ := 2*((∑ i∈range n,i)+j)
theorem row_start (n : ℕ) : 2*(∑ i∈range n,i)=n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    cases n with
    | zero => norm_num
    | succ k =>
      simp only [Nat.succ_sub_one] at *
      nlinarith
theorem middle (n : ℕ) (hn : n%2=1) : row n (n/2)=n^2-1 := by
  unfold row
  have h := row_start n
  have h2 : 2*(n/2)+1=n := by omega
  have h3 : n*(n-1)+n=n*n := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  rw [pow_two]
  omega
theorem answer : row 101 (101/2)=10200 := by rw [middle 101 (by decide)]; decide
#print axioms middle
#print axioms answer
end LeanMathProofs.Range0951_1000.N0988
