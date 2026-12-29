import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# Euclid 2018 Q7(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html
Eight people are assigned at random to four two-seat canoes. The ordered
distinct seat positions of the three named siblings are uniformly distributed:
all have exactly 5! extensions to a full seating. Number seats 0..7 and
canoes by integer division by 2. Distinct seat triples avoiding any equal
canoe label are precisely the favorable events.
-/
namespace LeanMathProofs.Range0151_0200.N0176
def allSeats : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b =>
    (List.range 8).map fun c => (a,b,c)
def triples : List (ℕ × ℕ × ℕ) := allSeats.filter fun t =>
  let (a,b,c) := t
  decide (a≠b ∧ a≠c ∧ b≠c)
def favorable : List (ℕ × ℕ × ℕ) := triples.filter fun t =>
  let (a,b,c) := t
  decide (a/2≠b/2 ∧ a/2≠c/2 ∧ b/2≠c/2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sample_count : triples.length=336 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem favorable_count : favorable.length=192 := by decide
theorem probability : (favorable.length:ℚ)/triples.length=4/7 := by
  rw [sample_count,favorable_count]
  norm_num
#print axioms sample_count
#print axioms favorable_count
#print axioms probability
end LeanMathProofs.Range0151_0200.N0176
