import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
/-! CEMC 2024 Fryer Q4(c). Sorted triples encode each candidate spinner
once. Independent fair spins have 9 equiprobable outcomes, so p=q=r
is precisely equality of the three ordered strict-win counts. -/
namespace LeanMathProofs.Range0701_0750.N0715
def choices : List ℕ := [1,3,4,6,7,9,11,12,13,14,16,17,19,20]
def triples (xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  xs.flatMap fun x => xs.flatMap fun y => (xs.filter fun z => decide (x<y ∧ y<z)).map fun z => (x,y,z)
def winCount (s t : ℕ × ℕ × ℕ) : ℕ :=
  let a := [s.1,s.2.1,s.2.2]
  let b := [t.1,t.2.1,t.2.2]
  (a.flatMap fun x => b.filter fun y => decide (y<x)).length
def erin : ℕ × ℕ × ℕ := (5,8,15)
def fynn : ℕ × ℕ × ℕ := (2,10,18)
def winners : List (ℕ × ℕ × ℕ) :=
  (triples choices).filter fun s => decide
     (winCount fynn erin = winCount erin s ∧ winCount erin s = winCount s fynn)
theorem triples_exact (xs : List ℕ) (x y z : ℕ) :
    (x,y,z)∈triples xs ↔ x∈xs ∧ y∈xs ∧ z∈xs ∧ x<y ∧ y<z := by
  simp [triples, and_assoc, and_left_comm, and_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem unique_choices : (triples choices).Nodup := by decide
theorem win_base : winCount fynn erin=5 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem answer : winners.length=20 := by decide
#print axioms triples_exact
#print axioms unique_choices
#print axioms win_base
#print axioms answer
end LeanMathProofs.Range0701_0750.N0715
