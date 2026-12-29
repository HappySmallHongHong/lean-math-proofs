import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024FermatContest.html
Q23. DE=x, BE=AC=y, BC=z. Similar right triangles BDE and BAC give
xz=y², Pythagoras for BDE gives x²+y²=120². Given x+z=288.
A positive configuration is attainable (x=50,y=10*sqrt119,z=238). -/
namespace LeanMathProofs.Range0451_0500.N0476
def config (x y z : ℝ) : Prop :=
  0<x ∧ 0<y ∧ y<z ∧ x*z=y^2 ∧ x^2+y^2=120^2 ∧ x+z=288
theorem length (x y z : ℝ) (h : config x y z) : x=50 := by
  obtain ⟨_,_,_,hs,hp,hl⟩:=h
  nlinarith [congrArg (fun t : ℝ => x*t) hl]
theorem attainable : config 50 (Real.sqrt 11900) 238 := by
  have hs : (Real.sqrt 11900)^2=11900 := Real.sq_sqrt (by norm_num)
  have hp : 0<Real.sqrt 11900 := Real.sqrt_pos.2 (by norm_num)
  have hl : Real.sqrt 11900<238 := by
    by_contra hn
    have hh : 238≤Real.sqrt 11900 := le_of_not_gt hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤Real.sqrt 11900+238 by linarith)]
  unfold config
  exact ⟨by norm_num,hp,hl,by nlinarith,by nlinarith,by norm_num⟩
#print axioms length
#print axioms attainable
end LeanMathProofs.Range0451_0500.N0476
