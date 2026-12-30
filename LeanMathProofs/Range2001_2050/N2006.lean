import Mathlib
/- LindSquareClusteringPendant — NetworkX square_clustering implementation lines623–659 denominator possible squares
Actual C4 on four vertices plus optional pendant on a neighbor with fifth isolated initially; same triangle-free central neighborhood and common square count, degree denominator changes square score1 to1/2. Pure abstract graph.
https://raw.githubusercontent.com/networkx/networkx/main/networkx/algorithms/cluster.py -/
namespace LeanMathProofs.Range2001_2050.N2006
def edge (extra:Bool) (i j:Fin 5) :=
  (i.val=0 ∧ (j.val=1 ∨ j.val=3)) ∨ (j.val=0 ∧ (i.val=1 ∨ i.val=3)) ∨
  (i.val=2 ∧ (j.val=1 ∨ j.val=3)) ∨ (j.val=2 ∧ (i.val=1 ∨ i.val=3)) ∨
  (extra=true ∧ ((i.val=1 ∧ j.val=4) ∨ (i.val=4 ∧ j.val=1)))
instance (e:Bool):DecidableRel (edge e) := fun i j=>by unfold edge;infer_instance
def deg (e:Bool) (i:Fin 5) := (Finset.univ.filter (edge e i)).card
def common (e:Bool) := (Finset.univ.filter fun i:Fin 5=>i≠0 ∧ edge e 1 i ∧ edge e 3 i).card
def squareCoefficient (q ku kw theta:ℚ) := q/(ku+kw-2-q-2*theta)
theorem actual_counts :
    deg false 0=2 ∧ deg true 0=2 ∧ common false=1 ∧ common true=1 ∧
    deg false 1=2 ∧ deg false 3=2 ∧ deg true 1=3 ∧ deg true 3=2 ∧
    ¬edge false 1 3 ∧ ¬edge true 1 3 := by decide
theorem pendant_reduces_square_score :
    squareCoefficient (common false) (deg false 1) (deg false 3) 0=1 ∧
    squareCoefficient (common true) (deg true 1) (deg true 3) 0=1/2 := by
  rcases actual_counts with ⟨_,_,a,b,c,d,e,f,_,_⟩
  rw [a,b,c,d,e,f];norm_num [squareCoefficient]
theorem both_triangle_free_at_center : ¬edge false 1 3 ∧ ¬edge true 1 3 := by decide
#print axioms actual_counts
#print axioms pendant_reduces_square_score
#print axioms both_triangle_free_at_center
end LeanMathProofs.Range2001_2050.N2006
