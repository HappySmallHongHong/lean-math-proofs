import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0750
def value (l : List ℕ) := l.foldl (fun a d => 10*a+d) 0
def perms : Finset (List ℕ) := ([3,4,5,6,7] : List ℕ).permutations'.toFinset
def good : Finset (List ℕ) := perms.filter (fun l => value l % 55=0)
theorem exact : good.image value = {63745,64735,73645,74635} := by decide +kernel
theorem count : good.card=4 := by decide +kernel
#print axioms exact
#print axioms count
end LeanMathProofs.Range0701_0750.N0750
