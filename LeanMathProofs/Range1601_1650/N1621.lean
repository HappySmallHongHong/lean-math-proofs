import Mathlib
namespace LeanMathProofs.Range1601_1650.N1621
/- Khuluq et al., EJGTA 2026 Theorem 2.1 proof Subcase 1.1,
the n=5 and n=7, t=2 explicitly printed cycles, exact label and
distance-antimagic weight permutations. Finite examples, not all t. -/
def weights (xs : List ℕ) : List ℕ :=
  (List.range xs.length).map (fun i =>
    xs[(i+xs.length-1) % xs.length]! + xs[(i+1) % xs.length]!)
def cycles5 : List (List ℕ) :=
  [[1,2,9,13,15],[3,4,10,8,16,12],[5,7,6,11,17,14]]
def cycles7 : List (List ℕ) :=
  [[2,19,11,4,18,17,9],[1,3,10,12,15,14],[5,6,7,8,13,16]]

theorem source_n5_labeling :
    cycles5.flatten.Perm ((List.range 17).map (·+1)) ∧
    (cycles5.flatMap weights).Perm ((List.range 17).map (·+10)) := by decide

theorem source_n7_labeling :
    cycles7.flatten.Perm ((List.range 19).map (·+1)) ∧
    (cycles7.flatMap weights).Perm ((List.range 19).map (·+11)) := by decide

#print axioms source_n5_labeling
#print axioms source_n7_labeling
end LeanMathProofs.Range1601_1650.N1621
