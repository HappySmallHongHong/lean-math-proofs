import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0827
/-- The common geometric ratio is allowed to be zero. -/
def Both (x y z w : ℝ) : Prop :=
  y-x=z-y ∧ (∃ r : ℝ, z=y*r ∧ w=z*r) ∧ x+w=16 ∧ y+z=8

theorem classification (x y z w : ℝ) :
    Both x y z w ↔ (x = -2 ∧ y=2 ∧ z=6 ∧ w=18) ∨
      (x=16 ∧ y=8 ∧ z=0 ∧ w=0) := by
  constructor
  · rintro ⟨h,⟨r,hr,hw⟩,hs,ht⟩
    have he : z*z=y*w := by rw [hw,hr]; ring
    have hx : x=3*y-8 := by linarith
    have hz : z=8-y := by linarith
    have hw' : w=24-3*y := by linarith
    rw [hz,hw'] at he
    have hy : (y-2)*(y-8)=0 := by nlinarith
    rcases mul_eq_zero.mp hy with h2|h8
    · left
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · right
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    · exact ⟨by norm_num,⟨3,by norm_num,by norm_num⟩,by norm_num,by norm_num⟩
    · exact ⟨by norm_num,⟨0,by norm_num,by norm_num⟩,by norm_num,by norm_num⟩
#print axioms classification
end LeanMathProofs.Range0801_0850.N0827
