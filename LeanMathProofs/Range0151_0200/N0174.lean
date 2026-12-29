import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Euclid 2017 Q5(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html
Triangle A=(1,2), B=(11,2), C=(k,6) is automatically nondegenerate.
The three disjuncts are the zero dot products at A,B,C respectively.
-/
namespace LeanMathProofs.Range0151_0200.N0174
def RightTriangle (k : ℝ) : Prop :=
  10*(k-1)=0 ∨ (-10)*(k-11)=0 ∨ (1-k)*(11-k)+16=0
theorem possible_coordinates (k : ℝ) :
    RightTriangle k ↔ k=1 ∨ k=3 ∨ k=9 ∨ k=11 := by
  constructor
  · rintro (h|h|h)
    · left; linarith
    · right; right; right; linarith
    · have hf : (k-3)*(k-9)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf | hf
      · right; left; linarith
      · right; right; left; linarith
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num [RightTriangle]
#print axioms possible_coordinates
end LeanMathProofs.Range0151_0200.N0174
