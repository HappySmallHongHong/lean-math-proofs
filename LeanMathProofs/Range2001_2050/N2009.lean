import Mathlib
/- SofferVazquezCapacityTriangle — Soffer and Vázquez arXiv cond-mat/0409686 §III maximum possible neighbor edges given residual degree budgets
Actual center connected to three neighbors with residual capacities1,1,0; enumerate all three possible neighbor edges showing max feasible edge count1; realized one edge gives ordinary1/3, degree-corrected1. Abstract graph only.
https://arxiv.org/pdf/cond-mat/0409686 -/
namespace LeanMathProofs.Range2001_2050.N2009
-- Neighbor edges (1,2),(1,3),(2,3) with residual degree caps (1,1,0).
def count (a b c:Bool) := (if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)
def feasible (a b c:Bool) :=
    (if a then 1 else 0)+(if b then 1 else 0)≤(1:ℕ) ∧
    (if a then 1 else 0)+(if c then 1 else 0)≤(1:ℕ) ∧
    (if b then 1 else 0)+(if c then 1 else 0)≤(0:ℕ)
theorem residual_capacity_max : ∀ a b c:Bool, feasible a b c → count a b c≤(1:ℕ) := by
  unfold feasible count
  decide
theorem attained_max : feasible true false false ∧ count true false false=(1:ℕ) := by unfold feasible count;decide
def graph (i j:Fin 4) := (i=0 ∧ j≠0) ∨ (j=0 ∧ i≠0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)
instance : DecidableRel graph := fun i j=>by unfold graph;infer_instance
def degree (i:Fin 4) := (Finset.univ.filter (graph i)).card
theorem actual_degrees : degree 0=3 ∧ degree 1=2 ∧ degree 2=2 ∧ degree 3=1 := by decide
theorem normalized_difference : ((count true false false:ℕ):ℚ)/3=1/3 ∧
    ((count true false false:ℕ):ℚ)/1=1 := by
  norm_num [count]
#print axioms residual_capacity_max
#print axioms attained_max
#print axioms actual_degrees
#print axioms normalized_difference
end LeanMathProofs.Range2001_2050.N2009
