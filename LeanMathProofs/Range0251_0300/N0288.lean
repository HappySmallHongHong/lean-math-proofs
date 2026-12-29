import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0288
-- Increasing lists of length five, equivalently five-element subsets of 1..8.
def validChoices : List (List ℕ) :=
  ([1,2,3,4,5,6,7,8].sublistsLen 5).filter
    (fun l => decide (l.sum=5*(l.getD 2 0)))
theorem choice_iff (l : List ℕ) :
    l∈validChoices ↔ List.Sublist l [1,2,3,4,5,6,7,8] ∧ l.length=5 ∧
    l.sum=5*(l.getD 2 0) := by
  simp only [validChoices,List.mem_filter,decide_eq_true_eq,List.mem_sublistsLen,and_assoc]
theorem distinct : validChoices.Nodup := by
  unfold validChoices
  apply List.Nodup.filter
  exact List.nodup_sublistsLen _ (by decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem count : validChoices.length = 10 := by decide +kernel
end LeanMathProofs.Range0251_0300.N0288
#print axioms LeanMathProofs.Range0251_0300.N0288.choice_iff
#print axioms LeanMathProofs.Range0251_0300.N0288.distinct
#print axioms LeanMathProofs.Range0251_0300.N0288.count
