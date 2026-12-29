import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q17. In right triangle PQR, PQ=5, area30. Let QR=b, PR=c, altitude QS=h.
Area and Pythagoras give 5b=60, c²=25+b², ch=60. -/
namespace LeanMathProofs.Range0551_0600.N0589
def valid (b c h : ℝ) : Prop := 0<b ∧ 0<c ∧ 0<h ∧ 5*b=60 ∧ c^2=25+b^2 ∧ c*h=60
theorem lengths (b c h : ℝ) :
    valid b c h ↔ b=12 ∧ c=13 ∧ h=60/13 := by
  constructor
  · rintro ⟨hb,hc,hh,h1,h2,h3⟩
    have hB : b=12 := by linarith
    rw [hB] at h2
    have hzero : (c-13)*(c+13)=0 := by nlinarith
    have hC : c=13 := by
      rcases mul_eq_zero.mp hzero with H|H <;> linarith
    rw [hC] at h3
    exact ⟨hB,hC,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [valid]
#print axioms lengths
end LeanMathProofs.Range0551_0600.N0589
