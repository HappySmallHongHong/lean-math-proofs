import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Hypatia 2009 Q3(c). A=(0,8), B=(2,0), C=(8,0).
T=(t,y) on AB, U=(u,y) on AC, horizontal line between y=0 and y=8.
The base TU and perpendicular height 8-y give triangle ATU area. -/
namespace LeanMathProofs.Range1051_1100.N1075

theorem horizontal_cut (y t u : ℝ) :
    (0≤y ∧ y≤8 ∧ y=8-4*t ∧ y=8-u ∧ (u-t)*(8-y)/2=27/2) ↔
      y=2 ∧ t=3/2 ∧ u=6 := by
  constructor
  · rintro ⟨_,hy,ht,hu,ha⟩
    have ht' : t=(8-y)/4 := by linarith
    have hu' : u=8-y := by linarith
    rw [ht',hu'] at ha
    have hf : (y-2)*(y-14)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h
    · exact ⟨by linarith,by linarith,by linarith⟩
    · linarith
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

#print axioms horizontal_cut
end LeanMathProofs.Range1051_1100.N1075
