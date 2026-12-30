import Mathlib
/- FlowHierarchyCycleClosure — NetworkX flow_hierarchy Notes edge fraction not in directed cycle
Actual directed 3-cycle plus one outbound tail edge, finite return paths length at most3 classify 1/4 acyclic edges; adding return edge makes all5 edges cyclic, hierarchy0. Abstract graph only.
https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.hierarchy.flow_hierarchy.html -/
namespace LeanMathProofs.Range2001_2050.N2008
def edge (close:Bool) (i j:Fin 4) :
    Prop := (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=3) ∨
      (close=true ∧ i=3 ∧ j=0)
instance (s:Bool):DecidableRel (edge s) := fun i j=>by unfold edge;infer_instance
def reach (s:Bool) (i j:Fin 4) :=
  edge s i j ∨ (∃ k:Fin 4,edge s i k ∧ edge s k j) ∨
  (∃ k l:Fin 4,edge s i k ∧ edge s k l ∧ edge s l j)
instance (s:Bool) (i j:Fin 4):Decidable (reach s i j) := by unfold reach;infer_instance
def arcs (s:Bool) := (Finset.univ : Finset (Fin 4×Fin 4)).filter fun p=>edge s p.1 p.2
def acyclic (s:Bool) := (arcs s).filter fun p=>¬reach s p.2 p.1
def hierarchy (a b:ℕ):ℚ := (a:ℚ)/b
theorem actual_counts : (arcs false).card=4 ∧ (acyclic false).card=1 ∧
    (arcs true).card=5 ∧ (acyclic true).card=0 := by decide
theorem closure_changes_hierarchy :
    hierarchy (acyclic false).card (arcs false).card=1/4 ∧
    hierarchy (acyclic true).card (arcs true).card=0 := by
  rcases actual_counts with ⟨a,b,c,d⟩
  rw [a,b,c,d];norm_num [hierarchy]
theorem tail_not_cyclic : ¬reach false 3 2 ∧ reach true 3 2 := by decide
#print axioms actual_counts
#print axioms closure_changes_hierarchy
#print axioms tail_not_cyclic
end LeanMathProofs.Range2001_2050.N2008
