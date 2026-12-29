import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Hypatia 2014 Q3(c). Centered coordinates for square base
A=(-10,-10,0), B=(-10,10,0), C=(10,10,0), D=(10,-10,0),
E=(0,0,h). G,H are midpoints of ED,EA. The trapezoid BCGH has
parallel edges of lengths 20,10; transverse displacement 15 and h/2. -/
namespace LeanMathProofs.Range0951_1000.N0959
theorem answer (h d area : ℝ) (_hh : 0<h) (hd:0<d)
    (hEA : 10^2+10^2+h^2=18^2)
    (htransverse : d^2=15^2+(h/2)^2)
    (harea : area=(20+10)*d/2) : area=240 := by
  have hhs : h^2=124 := by linarith
  have hds : d^2=256 := by nlinarith
  have hfac : (d-16)*(d+16)=0 := by nlinarith
  rcases mul_eq_zero.mp hfac with e|e <;> linarith
#print axioms answer
end LeanMathProofs.Range0951_1000.N0959
