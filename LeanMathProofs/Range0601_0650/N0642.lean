import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0642

abbrev Vertex := Fin 10

def diagonals : Finset (Vertex×Vertex) := Finset.univ.filter (fun p =>
  p.1.val+1<p.2.val ∧ p.2.val-p.1.val<9)

/-- In the regular decagon, cyclic separation 2 is shortest and 5 is longest. -/
def middle : Finset (Vertex×Vertex) := diagonals.filter (fun p =>
  p.2.val-p.1.val≠2 ∧ p.2.val-p.1.val≠8 ∧ p.2.val-p.1.val≠5)

theorem counts : diagonals.card=35 ∧ middle.card=20 := by decide +kernel

theorem probability : (middle.card:ℚ)/diagonals.card=4/7 := by
  rw [counts.1,counts.2]; norm_num

#print axioms counts
#print axioms probability
end LeanMathProofs.Range0601_0650.N0642
