import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1151_1200.N1200
/-- Tetrahedron CXYZ: CX=CY=6, CZ=8; XY=6 from the equilateral base,
XZ=YZ=10 by the perpendicular prism edge. Face XYZ has altitude sqrt(91).
The other three face areas are 9sqrt(3),24,24. -/
noncomputable def surface (h g : ℝ) := 6*h/2+6*8/2+6*8/2+6*g/2
theorem solution (h g : ℝ) (hh : 0≤h) (hg : 0≤g)
    (hh2 : h^2+3^2=6^2) (hg2 : g^2+3^2=10^2) :
    surface h g=48+9*Real.sqrt 3+3*Real.sqrt 91 := by
  have hs3 := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hs91 := Real.sq_sqrt (show (0:ℝ)≤91 by norm_num)
  have a : h=3*Real.sqrt 3 := by
    have hsq : h^2=(3*Real.sqrt 3)^2 := by nlinarith
    have hp : 0≤3*Real.sqrt 3 := by positivity
    nlinarith [mul_nonneg hh hp]
  have b : g=Real.sqrt 91 := by
    have hsq : g^2=(Real.sqrt 91)^2 := by nlinarith
    have hp : 0≤Real.sqrt 91 := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hg hp]
  rw [a,b]
  unfold surface
  ring
#print axioms solution
end LeanMathProofs.Range1151_1200.N1200
