import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Guts Round Q26.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=6
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=20
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1722

def positions : List ℕ → List ℤ
  | [] => [0]
  | n::ns => (positions ns).flatMap fun x => [x+n,x-n]
def steps : List ℕ := (List.range 10).map fun i => Nat.fib (i+1)
theorem steps_exact : steps=[1,1,2,3,5,8,13,21,34,55] := by decide
theorem total_paths : (positions steps).length=1024 := by decide
theorem total_distance : ((positions steps).map Int.natAbs).sum=59856 := by decide
theorem expected_distance :
    (((positions steps).map Int.natAbs).sum : ℚ)/(positions steps).length=3741/64 := by
  rw [total_distance,total_paths]
  norm_num
#print axioms total_distance
theorem fourth_step_large_before : ((positions [1,1,2]).filter (fun x=>decide (3<x.natAbs))).length=2 ∧ (positions [1,1,2]).length=8 := by decide
#print axioms fourth_step_large_before
#print axioms steps_exact
#print axioms total_paths
#print axioms expected_distance

end LeanMathProofs.Range1701_1750.N1722
