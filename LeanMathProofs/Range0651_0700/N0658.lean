import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019FermatContest.html
Q22. Normalize large circle center O=(0,0), radius R, P=(R,0),
Q=(-R,0), S=(0,R), U=(0,-R). Since QV=9, V=(-R+9,0);
small circle center midpoint VP is (9/2,0), radius R-9/2.
ST=5 gives T=(0,R-5). Equation for T lying on small circle. -/
namespace LeanMathProofs.Range0651_0700.N0658
def valid (R r : ℝ) : Prop :=
  0<R ∧ 0<r ∧ r=R-9/2 ∧ -R≤R-5 ∧ (9/2)^2+(R-5)^2=r^2
theorem radii (R r : ℝ) : valid R r ↔ R=25 ∧ r=41/2 := by
  constructor
  · rintro ⟨_,_,hR,_,h⟩
    rw [hR] at h
    have : R=25 := by nlinarith
    exact ⟨this,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [valid]
theorem diameter_sum (R r : ℝ) (h : valid R r) : 2*R+2*r=91 := by
  obtain ⟨rfl,rfl⟩:=(radii R r).mp h
  norm_num
#print axioms radii
#print axioms diameter_sum
end LeanMathProofs.Range0651_0700.N0658
