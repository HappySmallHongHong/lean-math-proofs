import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Galois 2006 Q3(c). P=(x,y) is in the first quadrant on AB;
the rectangle with coordinate axes has area xy. -/
namespace LeanMathProofs.Range1051_1100.N1066

theorem rectangle_points (x y : ℝ) :
    (0<x ∧ 0<y ∧ y=16-2*x ∧ x*y=30) ↔
      (x=3 ∧ y=10) ∨ (x=5 ∧ y=6) := by
  constructor
  · rintro ⟨_,_,hl,ha⟩
    rw [hl] at ha
    have h : (x-3)*(x-5)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

#print axioms rectangle_points
end LeanMathProofs.Range1051_1100.N1066
