import Mathlib

/- SilverMealCounterexample — Reformulated Silver-Meal 2023 Section2.1 average cost formula
Silver-Meal average-cost extension criterion and explicit positive-demand four-period global counterexample (setup10,holding1): early stop cost23, all-four19.
https://www.mdpi.com/2075-1680/12/7/661 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1819
def total (fixed hold : ℝ) (demands : List ℝ) :=
 fixed + hold * (demands.zipIdx.map (fun q => (q.2:ℝ)*q.1)).sum
def avg (fixed hold : ℝ) (demands : List ℝ) := total fixed hold demands / demands.length
theorem extension_criterion (cost marginal n : ℝ) (hn : 0<n) :
 (cost+marginal)/(n+1)≤cost/n ↔ marginal≤cost/n := by
 rw [div_le_div_iff₀ (by linarith) hn,le_div_iff₀ hn]
 constructor <;> intro h <;> nlinarith
theorem actual_averages :
 avg 10 1 [1]=10 ∧ avg 10 1 [1,1]=11/2 ∧ avg 10 1 [1,1,1]=13/3 ∧ avg 10 1 [1,1,1,2]=19/4 := by
 norm_num [avg,total,List.zipIdx]
theorem first_increase :
 avg 10 1 [1,1]<avg 10 1 [1] ∧ avg 10 1 [1,1,1]<avg 10 1 [1,1] ∧
 avg 10 1 [1,1,1]<avg 10 1 [1,1,1,2] := by
 rw [actual_averages.1,actual_averages.2.1,actual_averages.2.2.1,actual_averages.2.2.2]; norm_num
theorem counterexample :
 total 10 1 [1,1,1]+total 10 1 [2]=23 ∧ total 10 1 [1,1,1,2]=19 ∧
 total 10 1 [1,1,1,2]<total 10 1 [1,1,1]+total 10 1 [2] := by
 norm_num [total,List.zipIdx]
#print axioms extension_criterion
#print axioms actual_averages
#print axioms first_increase
#print axioms counterexample
end LeanMathProofs.Range1801_1850.N1819
