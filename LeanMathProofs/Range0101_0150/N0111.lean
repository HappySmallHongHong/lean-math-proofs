import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
/-!
# Euclid 2023 Q6(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html
A triangle of area 770 is divided by parallel lines into eleven equal-height
strips. For each k the similar top triangle has area 770*(k/11)^2.
The shaded strips, starting at the apex, are k=1,3,5,7,9,11.
-/
namespace LeanMathProofs.Range0101_0150.N0111
open Finset
noncomputable def topArea (k : ℕ) : ℝ := 770*((k:ℝ)/11)^2
noncomputable def shadedArea : ℝ := ∑ i ∈ range 6, (topArea (2*i+1)-topArea (2*i))
theorem shaded_area : shadedArea=420 := by
  norm_num [shadedArea,topArea,Finset.sum_range_succ]
#print axioms shaded_area
end LeanMathProofs.Range0101_0150.N0111
