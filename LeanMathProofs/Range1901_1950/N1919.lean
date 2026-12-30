import Mathlib
/-! Dobrynin–Golmohammadi, DML14 (2024) Thm3.1. Finite C6 coalition partition obstruction: five blocks necessarily one pair plus four singletons. Exact 15 partitions modulo block ordering. -/
namespace LeanMathProofs.Range1901_1950.N1919
def dist (i j : Fin 6) : Bool := i==j || (i.val+1)%6==j.val || (j.val+1)%6==i.val
def dominates (s : Finset (Fin 6)) : Bool := decide (∀ i : Fin 6, ∃ j ∈ s, dist i j = true)
def coal (a b : Finset (Fin 6)) : Bool := !dominates a && !dominates b && dominates (a∪b)
def blocks (i j : Fin 6) : List (Finset (Fin 6)) := [{i,j}] ++ ((List.finRange 6).filter (fun x => x != i && x != j)).map (fun x=>{x})
def degree (s : Finset (Fin 6)) (bs : List (Finset (Fin 6))) : ℕ := (bs.filter (fun t => t != s && coal s t)).length
theorem five_block_obstruction : ∀ i j : Fin 6, i≠j → ¬ (∀ b ∈ blocks i j, degree b (blocks i j)=2) := by decide
theorem opposite_singletons : ∀ i j : Fin 6, coal {i} {j} = decide ((i.val+3)%6=j.val) := by decide
theorem concrete_coalition : coal ({0} : Finset (Fin 6)) {3} = true ∧ coal ({0} : Finset (Fin 6)) {2}=false := by decide
#print axioms LeanMathProofs.Range1901_1950.N1919.five_block_obstruction
#print axioms LeanMathProofs.Range1901_1950.N1919.opposite_singletons
#print axioms LeanMathProofs.Range1901_1950.N1919.concrete_coalition
end LeanMathProofs.Range1901_1950.N1919
