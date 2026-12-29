import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

/-! Crux 51(8), pp.367–368, MA313; USAMTS 1998–99 R3 P3. -/
namespace LeanMathProofs.Range0151_0200.N0153

def good (a b c d e f g h i : ℕ) : Prop :=
  9∣a+b+c ∧ 9∣d+e+f ∧ 9∣g+h+i ∧
  9∣a+d+g ∧ 9∣b+e+h ∧ 9∣c+f+i ∧
  9∣a+e+i ∧ 9∣c+e+g

theorem center (a b c d e f g h i : ℕ)
    (hp : [a,b,c,d,e,f,g,h,i].Perm [1,2,3,4,5,6,7,8,9])
    (hm : good a b c d e f g h i) : 3∣e := by
  have hs := hp.sum_eq
  norm_num at hs
  unfold good at hm
  omega

theorem attained : [1,5,3,8,6,4,9,7,2].Perm [1,2,3,4,5,6,7,8,9] ∧
    good 1 5 3 8 6 4 9 7 2 := by
  constructor
  · decide
  · unfold good; decide
end LeanMathProofs.Range0151_0200.N0153
#print axioms LeanMathProofs.Range0151_0200.N0153.center
#print axioms LeanMathProofs.Range0151_0200.N0153.attained
