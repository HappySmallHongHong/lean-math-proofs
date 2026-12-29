import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Fryer 2009 Q3(d).
The outer circle has radius OB=OC+CB=68; inner diameters AC=100,
CB=36. K and M are midpoint centres, distance68. A common tangent
has perpendicular distances KS=50 and ME=18; SE and their difference
give the right triangle formed by projecting centre line onto tangent. -/
namespace LeanMathProofs.Range1051_1100.N1062

theorem tangent_area (k m dist se : ℝ) (hse : 0≤se)
    (hk : 2*k=2*(32+36)-36) (hm : 2*m=36) (hd : dist=k+m)
    (hp : se^2+(k-m)^2=dist^2) :
    k=50 ∧ m=18 ∧ se=60 ∧ (k+m)*se/2=2040 := by
  have hk' : k=50 := by linarith
  have hm' : m=18 := by linarith
  have hd' : dist=68 := by linarith
  rw [hk',hm',hd'] at hp
  have hf : (se-60)*(se+60)=0 := by nlinarith
  have h60 := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
  rw [hk',hm',h60]
  norm_num

#print axioms tangent_area
end LeanMathProofs.Range1051_1100.N1062
