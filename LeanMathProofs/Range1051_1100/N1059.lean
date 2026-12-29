import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Fryer 2006 Q3(c). Three congruent isosceles triangles:
outer trapezoid bases 12 and 24. The midpoint segment has length 18. -/
namespace LeanMathProofs.Range1051_1100.N1059

noncomputable def area (a b h : ℝ) : ℝ := (a+b)*h/2

theorem midpoint_area_ratio (h : ℝ) (hh : 0<h) :
    area 12 18 (h/2) / area 18 24 (h/2) = 5/7 := by
  unfold area
  field_simp
  ring

theorem from_triangle_height (h : ℝ) (hh : 0<h)
    (hpyth : h^2+6^2=10^2) :
    h=8 ∧ area 12 18 (h/2)=60 ∧ area 18 24 (h/2)=84 := by
  have hh' : (h-8)*(h+8)=0 := by nlinarith
  have h8 := sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (by positivity))
  rw [h8]
  norm_num [area]

#print axioms midpoint_area_ratio
#print axioms from_triangle_height
end LeanMathProofs.Range1051_1100.N1059
