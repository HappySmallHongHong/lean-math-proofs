import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026FermatContest.html
Q21. Two points of y=-3x²+4x+27 have midpoint origin. P has positive
ordinate. Classify both points. -/
namespace LeanMathProofs.Range0501_0550.N0542
def config (x y u v : ℝ) : Prop :=
  y=-3*x^2+4*x+27 ∧ v=-3*u^2+4*u+27 ∧ x+u=0 ∧ y+v=0 ∧ 0<y
theorem points (x y u v : ℝ) : config x y u v ↔ x=3 ∧ y=12 ∧ u=-3 ∧ v=-12 := by
  constructor
  · rintro ⟨hy,hv,hx,hv2,hpos⟩
    have hu : u=-x := by linarith
    rw [hu] at hv
    have hs : x^2=9 := by nlinarith
    have hxy : y=4*x := by nlinarith
    have hxpos : 0<x := by linarith
    have hzero : (x-3)*(x+3)=0 := by nlinarith
    have hroot : x=3 := by
      rcases mul_eq_zero.mp hzero with h|h <;> linarith
    exact ⟨hroot,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [config]
#print axioms points
end LeanMathProofs.Range0501_0550.N0542
