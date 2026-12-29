import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# Euclid 2017 Q9(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html
Represent permutations of 1,2,3,4 by distinct four-tuples from that range.
Every valid tuple occurs once in the nested list enumeration. For natural
numbers, (a-b)+(b-a) is the absolute difference. The average is the
exact rational total divided by the number of permutations.
-/
namespace LeanMathProofs.Range0151_0200.N0175
def values : List ℕ := [1,2,3,4]
def distincts (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c,d) := t
  decide (a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d)
def permutations : List (ℕ × ℕ × ℕ × ℕ) :=
  ((values.flatMap fun a => values.flatMap fun b =>
     values.flatMap fun c => values.map fun d => (a,b,c,d)).filter distincts)
def objective (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (a,b,c,d) := t
  (a-b)+(b-a)+(c-d)+(d-c)
theorem sample_count : permutations.length=24 := by decide
theorem total_objective : (permutations.map objective).sum=80 := by decide
theorem mean : ((permutations.map objective).sum:ℚ)/permutations.length=10/3 := by
  rw [sample_count,total_objective]
  norm_num
#print axioms sample_count
#print axioms total_objective
#print axioms mean
end LeanMathProofs.Range0151_0200.N0175
