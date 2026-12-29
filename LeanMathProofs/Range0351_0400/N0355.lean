import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0355
def adjacentOK : List ℕ → Bool
| [] => true
| [_] => true
| a::b::xs => decide (Nat.gcd a b=1) && adjacentOK (b::xs)
def rimOK (l : List ℕ) : Bool :=
  adjacentOK l && decide (Nat.gcd (l.headD 0) (l.getLastD 0)=1)
def legal : List (List ℕ) := [1,2,3,4,5,6,7,8].permutations'.filter rimOK
theorem legal_iff (l : List ℕ) :
    l∈legal ↔ l.Perm [1,2,3,4,5,6,7,8] ∧ rimOK l = true := by
  simp only [legal,List.mem_filter,List.mem_permutations']
theorem distinct : legal.Nodup := by
  unfold legal
  exact List.Nodup.filter _ ((List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem count : legal.length=576 := by decide +kernel
end LeanMathProofs.Range0351_0400.N0355
#print axioms LeanMathProofs.Range0351_0400.N0355.legal_iff
#print axioms LeanMathProofs.Range0351_0400.N0355.distinct
#print axioms LeanMathProofs.Range0351_0400.N0355.count
