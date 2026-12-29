import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Hypatia 2006 Q3(c).
Q=(x,y) on the line through (7,-1) and (-1,7). The dot product of
QO and QA, with A=(10,-10), is zero iff the angle is right. -/
namespace LeanMathProofs.Range1051_1100.N1072

theorem right_angle_points (x y : ℝ) :
    (x+y=6 ∧ (-x)*(10-x)+(-y)*(-10-y)=0) ↔
      (x=4 ∧ y=2) ∨ (x=12 ∧ y= -6) := by
  constructor
  · rintro ⟨hl,hd⟩
    have hy : y=6-x := by linarith
    rw [hy] at hd
    have hf : (x-4)*(x-12)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

#print axioms right_angle_points
end LeanMathProofs.Range1051_1100.N1072
