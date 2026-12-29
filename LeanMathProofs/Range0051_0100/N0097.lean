import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-!
# Crux Mathematicorum 5182, Michael Friday, Vol. 52(9), p.454 (2026).
Source: https://cms.math.ca/wp-content/uploads/2026/12/Wholeissue_52_9_v2.pdf
Normalize B=(0,0), C=(l,0), A=(x,y), l>0 and y≠0.
The CA and AB perpendicular bisectors intersect BC at (b1,0),(c1,0);
equidistance is expressed by hb1 and hc1. The intersections exist uniquely
when x≠0,l (otherwise the corresponding bisector is parallel to BC).
The circumcenter O lies at (l/2,o) and the orthocenter H at (x,h);
ho expresses equal circumradii and hh the altitude from B. Thus the Euler
line is horizontal when o=h, and the nine-point center is on BC when
(o+h)/2=0. If O=H the ordinary Euler line is not uniquely defined;
the formula is its natural equal-height extension to that degeneracy.
-/
namespace LeanMathProofs.Range0051_0100.N0097
theorem perpendicular_bisector_distance_iff
    (l x y b1 c1 o h : ℝ)
    (hl : 0<l) (hx : x≠0) (hxl : x≠l) (hy : y≠0)
    (hb1 : (b1-x)^2+y^2=(b1-l)^2)
    (hc1 : (c1-x)^2+y^2=c1^2)
    (ho : (l/2-x)^2+(o-y)^2=(l/2)^2+o^2)
    (hh : (x-l)*x+y*h=0) :
    |b1-c1|=l ↔ o=h ∨ (o+h)/2=0 := by
  have hb : 2*(x-l)*b1=x^2+y^2-l^2 := by linarith [hb1]
  have hc : 2*x*c1=x^2+y^2 := by linarith [hc1]
  have ho' : 2*y*o=x^2+y^2-l*x := by linarith [ho]
  have hh' : y*h = -x*(x-l) := by linarith [hh]
  have he : 2*x*(x-l)*(b1-c1)=2*y*l*o := by
    linear_combination x*hb-(x-l)*hc-l*ho'
  have he' : 2*y*(h*(b1-c1)+l*o)=0 := by
    linear_combination 2*(b1-c1)*hh'-he
  have hprod : h*(b1-c1)+l*o=0 :=
    (mul_eq_zero.mp he').resolve_left (mul_ne_zero (by norm_num) hy)
  have hhn : h≠0 := by
    intro hz
    rw [hz,mul_zero] at hh'
    exact (mul_ne_zero (neg_ne_zero.mpr hx) (sub_ne_zero.mpr hxl)) hh'.symm
  constructor
  · intro hd
    by_cases hp : 0≤b1-c1
    · rw [abs_of_nonneg hp] at hd
      rw [hd] at hprod
      have hf : l*(o+h)=0 := by linear_combination hprod
      have hs := (mul_eq_zero.mp hf).resolve_left (ne_of_gt hl)
      right
      linarith
    · rw [abs_of_neg (lt_of_not_ge hp)] at hd
      have hd' : b1-c1 = -l := by linarith
      rw [hd'] at hprod
      have hf : l*(o-h)=0 := by linear_combination hprod
      exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (ne_of_gt hl)))
  · rintro (heq|heq)
    · rw [heq] at hprod
      have hf : h*(b1-c1+l)=0 := by linear_combination hprod
      have hd : b1-c1 = -l := by
        linarith [(mul_eq_zero.mp hf).resolve_left hhn]
      rw [hd,abs_neg,abs_of_pos hl]
    · have heq' : o = -h := by linarith
      rw [heq'] at hprod
      have hf : h*(b1-c1-l)=0 := by linear_combination hprod
      have hd : b1-c1 = l := by
        linarith [(mul_eq_zero.mp hf).resolve_left hhn]
      rw [hd,abs_of_pos hl]
#print axioms perpendicular_bisector_distance_iff
end LeanMathProofs.Range0051_0100.N0097
