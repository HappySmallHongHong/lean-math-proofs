import Mathlib.Tactic
/-! Fuchs et al, Náboj – A somehow different competition,
Mathematics Competitions 34(1) (2021), p57, Náboj 2015 P44.
https://www.wfnmc.org/Journal%202021%201.pdf#page=59 .
Times measured in hours after noon, car-relative reference frame. -/
namespace LeanMathProofs.Range1001_1050.N1033
def Fits (v b m : ℝ) : Prop := v≠0 ∧ m=5*v ∧ 2*m=4*b
theorem unique_meeting (v b m t : ℝ) (h : Fits v b m) :
    (v*t=b*(t-2)) ↔ t=10/3 := by
  obtain ⟨hv,hm,hb⟩ := h
  have hbb : b=5*v/2 := by linarith
  rw [hbb]
  constructor
  · intro he
    have hmul : v*(3*t-10)=0 := by nlinarith
    exact (by linarith [ (mul_eq_zero.mp hmul).resolve_left hv ])
  · rintro rfl
    ring
theorem feasible : Fits 2 5 10 ∧ (2:ℝ)*(10/3)=5*(10/3-2) := by norm_num [Fits]
#print axioms unique_meeting
#print axioms feasible
end LeanMathProofs.Range1001_1050.N1033
