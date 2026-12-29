import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic
/- Yonghui Ren, JMI20 (2026), Theorem 2.5, equations (5)-(6), p.1152.
   https://files.ele-math.com/articles/jmi-20-69.pdf#page=6.
   Quantitative comparison of transformed differences, positive denominators. -/
namespace LeanMathProofs.Range0851_0900.N0854
open Set
theorem solution (J:Set ℝ) (φ:ℝ→ℝ) (hc:ConvexOn ℝ J φ) (hm:StrictMonoOn φ J)
    (x y z w α:ℝ) (hx:x∈J) (hy:y∈J) (hz:z∈J) (hw:w∈J)
    (hxy:y<x) (hwz:w<z) (hyw:y≤w) (hxz:x≤z) (_hα:0≤α)
    (hlen:(x-y)/(z-w)≤α) :
    (φ x-φ y)/(φ z-φ w)≤α := by
  have H : (φ x-φ y)/(x-y)≤(φ z-φ w)/(z-w) := by
    have A : (φ x-φ y)/(x-y)≤(φ z-φ y)/(z-y) :=
      hc.secant_mono hy hx hz hxy.ne' (hxy.trans_le hxz).ne' hxz
    have B := hc.secant_mono hz hy hw (hxy.trans_le hxz).ne hwz.ne hyw
    have C : (φ z-φ y)/(z-y)≤(φ z-φ w)/(z-w) := by
      rw [←neg_div_neg_eq (φ y-φ z) (y-z),neg_sub,neg_sub,←neg_div_neg_eq (φ w-φ z) (w-z),neg_sub,neg_sub] at B
      exact B
    exact A.trans C
  have hzφ : 0<φ z-φ w := sub_pos.mpr (hm hw hz hwz)
  have h1 := (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hwz)).mp H
  have h2 := (div_le_iff₀ (sub_pos.mpr hwz)).mp hlen
  have h3 := mul_le_mul_of_nonneg_right h2 hzφ.le
  apply (div_le_iff₀ hzφ).mpr
  have h4 : (φ x-φ y)*(z-w)≤α*(φ z-φ w)*(z-w) := by nlinarith only [h1,h3]
  exact le_of_mul_le_mul_right h4 (sub_pos.mpr hwz)
#print axioms solution
end LeanMathProofs.Range0851_0900.N0854
