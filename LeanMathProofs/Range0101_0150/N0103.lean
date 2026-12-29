import Mathlib.Data.List.Permutation
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0101_0150.N0103

def layouts : List (List ℕ) := [1,2,3,4,5,6].permutations'
-- top, bottom, and the four lateral faces in cyclic order.
def views : List ℕ → List ℕ
  | [t,_,a,b,c,d] => [t+a+b,t+b+c,t+c+d,t+d+a]
  | _ => []
def valid (s : List ℕ) : Bool := (views s).contains 9 && (views s).contains 14 && (views s).contains 15
def bottom (s : List ℕ) := s[1]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem all_bottoms : (layouts.filter valid).map bottom = [2,2,2,2,2,2,2,2] := by decide +kernel

theorem solution (s : List ℕ) (hs : s.Perm [1,2,3,4,5,6])
    (h : valid s = true) : bottom s = 2 := by
  have hm : s∈layouts.filter valid := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_permutations'.mpr hs,h⟩
  have hi : bottom s ∈ (layouts.filter valid).map bottom := List.mem_map.mpr ⟨s,hm,rfl⟩
  rw [all_bottoms] at hi
  simpa using hi

theorem attained : ∃ s : List ℕ, s.Perm [1,2,3,4,5,6] ∧ valid s = true := by
  refine ⟨[5,2,1,3,6,4], ?_, by decide⟩
  decide
end LeanMathProofs.Range0101_0150.N0103
#print axioms LeanMathProofs.Range0101_0150.N0103.solution
#print axioms LeanMathProofs.Range0101_0150.N0103.attained
