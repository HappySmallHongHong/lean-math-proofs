import Mathlib
/- MonesReachingHierarchy — NetworkX reaching.py lines118,201, Mones local unweighted reach fraction and global /(n-1)
Actual four-node directed chain and out-star, reachable paths length at most3, exact local counts and global hierarchy2/3 vs1. Pure abstract graph.
https://raw.githubusercontent.com/networkx/networkx/main/networkx/algorithms/centrality/reaching.py -/
namespace LeanMathProofs.Range2001_2050.N2007
def adj (star:Bool) (i j:Fin 4) : Bool :=
  if star then decide (i=0 ∧ j≠0) else decide (j.val=i.val+1)
def reach (star:Bool) (i j:Fin 4) : Prop :=
  adj star i j=true ∨ (∃ k:Fin 4,adj star i k=true ∧ adj star k j=true) ∨
  (∃ k l:Fin 4,adj star i k=true ∧ adj star k l=true ∧ adj star l j=true)
instance (s:Bool) (i j:Fin 4):Decidable (reach s i j) := by unfold reach;infer_instance
def rc (s:Bool) (i:Fin 4) := (Finset.univ.filter fun j=>j≠i ∧ reach s i j).card
def localScore (n:ℕ) : ℚ := (n:ℚ)/3
def globalScore (a b c d:ℕ) : ℚ := (4*localScore (max (max a b) (max c d))-(localScore a+localScore b+localScore c+localScore d))/3
theorem actual_chain_reach : rc false 0=3 ∧ rc false 1=2 ∧ rc false 2=1 ∧ rc false 3=0 := by decide
theorem actual_star_reach : rc true 0=3 ∧ rc true 1=0 ∧ rc true 2=0 ∧ rc true 3=0 := by decide
theorem global_hierarchy_contrast :
    globalScore (rc false 0) (rc false 1) (rc false 2) (rc false 3)=2/3 ∧
    globalScore (rc true 0) (rc true 1) (rc true 2) (rc true 3)=1 := by
  rcases actual_chain_reach with ⟨a,b,c,d⟩
  rcases actual_star_reach with ⟨e,f,g,h⟩
  rw [a,b,c,d,e,f,g,h]
  norm_num [globalScore,localScore,max_def]
#print axioms actual_chain_reach
#print axioms actual_star_reach
#print axioms global_hierarchy_contrast
end LeanMathProofs.Range2001_2050.N2007
