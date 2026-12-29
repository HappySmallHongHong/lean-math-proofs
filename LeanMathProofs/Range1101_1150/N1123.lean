import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! CEMC Fryer 2005 Q4(b). Four successive segment lengths a,b,c,d.
Every interval between two of five ordered points is one of these
ten sums; each basic segment appears an even number of times. -/
namespace LeanMathProofs.Range1101_1150.N1123

def distances (a b c d : ℕ) : List ℕ :=
  [a,a+b,a+b+c,a+b+c+d,b,b+c,b+c+d,c,c+d,d]

theorem super_sum (a b c d : ℕ) :
    (distances a b c d).sum=4*a+6*b+6*c+4*d := by
  simp [distances]
  omega

theorem cannot_be_one_to_ten (a b c d : ℕ) :
    ¬ (distances a b c d).Perm [1,2,3,4,5,6,7,8,9,10] := by
  intro hp
  have hs := hp.sum_eq
  rw [super_sum] at hs
  norm_num at hs
  omega

#print axioms super_sum
#print axioms cannot_be_one_to_ten
end LeanMathProofs.Range1101_1150.N1123
