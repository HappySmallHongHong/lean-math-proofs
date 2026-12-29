import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
/-! CEMC 2024 Fryer Q4(b). The sorted 3-label choices encode each spinner
once; nine ordered pairs of equally likely spins give the win count. -/
namespace LeanMathProofs.Range0701_0750.N0714
def choices : List ℕ := [2,3,4,6,7,8,9]
def triples (xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  xs.flatMap fun x => xs.flatMap fun y => (xs.filter fun z => decide (x<y ∧ y<z)).map fun z => (x,y,z)
def winCount (s t : ℕ × ℕ × ℕ) : ℕ :=
  let a := [s.1,s.2.1,s.2.2]
  let b := [t.1,t.2.1,t.2.2]
  (a.flatMap fun x => b.filter fun y => decide (y<x)).length
def winners : List (ℕ × ℕ × ℕ) :=
  (triples choices).filter fun s => decide (winCount (1,5,10) s < winCount s (1,5,10))
theorem triples_exact (xs : List ℕ) (x y z : ℕ) :
    (x,y,z)∈triples xs ↔ x∈xs ∧ y∈xs ∧ z∈xs ∧ x<y ∧ y<z := by
  simp [triples, and_assoc, and_left_comm, and_comm]
theorem unique_choices : (triples choices).Nodup := by decide
theorem answer : winners.length=22 := by decide
#print axioms triples_exact
#print axioms unique_choices
#print axioms answer
end LeanMathProofs.Range0701_0750.N0714
