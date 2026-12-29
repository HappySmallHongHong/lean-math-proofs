import Mathlib.Data.List.Permutation
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0414

def labelings : List (List ℕ) := ([0,1,2,3,4,5] : List ℕ).permutations'

def valid (l : List ℕ) : Bool :=
  (List.range 6).all fun i => l[i]! / 2 != l[(i+1)%6]! / 2

def admissible := labelings.filter valid

theorem all_labelings (l : List ℕ) :
    l ∈ labelings ↔ l.Perm [0,1,2,3,4,5] := by
  exact List.mem_permutations'

theorem no_repeated_labeling : labelings.Nodup := by
  apply (List.permutations_perm_permutations' _).nodup_iff.mp
  exact List.nodup_permutations _ (by decide)

theorem fixed_vertices : admissible.length = 192 := by decide +kernel

theorem rotations_identified :
    (admissible.filter (fun l => l.head! == 0)).length = 32 := by decide +kernel

#print axioms all_labelings
#print axioms no_repeated_labeling
#print axioms fixed_vertices
#print axioms rotations_identified
end LeanMathProofs.Range0401_0450.N0414
