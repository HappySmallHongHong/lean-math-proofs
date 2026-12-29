import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024FermatContest.html
Q20. Cylinder radius R, height H; cone radius R/2 with base on bottom
and height H. Water depth with cone is H/2; above-water similar cone has
radius R/4 and height H/2. Equality of liquid volume before and after
removal of cone. -/
namespace LeanMathProofs.Range0451_0500.N0473
noncomputable def coneVol (r h : ℝ) := Real.pi*r^2*h/3
noncomputable def cylVol (r h : ℝ) := Real.pi*r^2*h
theorem depth_iff (R H d : ℝ) (hR : 0<R) (_hH : 0<H) :
    cylVol R d = cylVol R (H/2) -
      (coneVol (R/2) H-coneVol (R/4) (H/2)) ↔ d=41*H/96 := by
  unfold cylVol coneVol
  have hp : 0<Real.pi*R^2 := mul_pos Real.pi_pos (sq_pos_of_pos hR)
  constructor
  · intro he
    have hz : (Real.pi*R^2)*(d-41*H/96)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with H0|H0
    · exact False.elim ((ne_of_gt hp) H0)
    · linarith
  · intro he
    rw [he]
    ring
#print axioms depth_iff
end LeanMathProofs.Range0451_0500.N0473
