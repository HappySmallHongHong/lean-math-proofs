import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1280
/-- Theorem 5 of Zhang–Liu–Song, Mathematics 2026, 3023.
The forgotten-Sombor sum is bounded by hyperbolic Sombor with positive endpoints. -/
theorem bounds {ι : Type*} (s : Finset ι) (x y : ι→ℝ) (δ Δ : ℝ)
    (hd : 0<δ) (hδ : ∀ i∈s,δ≤x i) (hxy : ∀ i∈s,x i≤y i)
    (hΔ : ∀ i∈s,y i≤Δ) :
    (1/Δ^2)*(∑ i∈s,Real.sqrt (x i^4+y i^4)) ≤ (∑ i∈s, Real.sqrt (x i^2+y i^2)/x i) ∧
    (∑ i∈s,Real.sqrt (x i^2+y i^2)/x i) ≤ (1/δ^2)*(∑ i∈s,Real.sqrt (x i^4+y i^4)) := by
  have hp : ∀ i∈s, (1/Δ^2)*Real.sqrt (x i^4+y i^4) ≤ Real.sqrt (x i^2+y i^2)/x i ∧
    Real.sqrt (x i^2+y i^2)/x i ≤ (1/δ^2)*Real.sqrt (x i^4+y i^4) := by
    intro i hi
    have hx : 0<x i := lt_of_lt_of_le hd (hδ i hi)
    have hy : 0<y i := lt_of_lt_of_le hx (hxy i hi)
    have hD : 0<Δ := lt_of_lt_of_le hy (hΔ i hi)
    have hxx : x i^2≤y i^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hxy i hi)) (add_nonneg hx.le hy.le)]
    have hxD : x i^2≤Δ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ((hxy i hi).trans (hΔ i hi))) (add_nonneg hx.le hD.le)]
    have hyD : y i^2≤Δ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hΔ i hi)) (add_nonneg hy.le hD.le)]
    have hdx : δ^2≤x i^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hδ i hi)) (add_nonneg hd.le hx.le)]
    have hs2 := Real.sq_sqrt (show 0≤x i^2+y i^2 by positivity)
    have hs4 := Real.sq_sqrt (show 0≤x i^4+y i^4 by positivity)
    have h1 : x i*Real.sqrt (x i^2+y i^2)≤Real.sqrt (x i^4+y i^4) := by
      have hn : 0≤x i*Real.sqrt (x i^2+y i^2) := by positivity
      apply (sq_le_sq₀ hn (Real.sqrt_nonneg _)).1
      rw [mul_pow, hs2, hs4]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxx) (sq_nonneg (y i))]
    have h2 : Real.sqrt (x i^4+y i^4) ≤ Δ*Real.sqrt (x i^2+y i^2) := by
      have hn : 0≤Δ*Real.sqrt (x i^2+y i^2) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hxD) (sq_nonneg (x i)),
        mul_nonneg (sub_nonneg.mpr hyD) (sq_nonneg (y i))]
    constructor
    · apply (le_div_iff₀ hx).2
      have hXD : x i≤Δ := (hxy i hi).trans (hΔ i hi)
      calc
        _ = (x i/Δ^2)*Real.sqrt (x i^4+y i^4) := by ring
        _ ≤ (x i/Δ^2)*(Δ*Real.sqrt (x i^2+y i^2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (x i/Δ)*Real.sqrt (x i^2+y i^2) := by field_simp; ring
        _ ≤ 1*Real.sqrt (x i^2+y i^2) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).2 (by simpa using hXD)) (Real.sqrt_nonneg _)
        _ = _ := one_mul _
    · apply (div_le_iff₀ hx).2
      have hfrac : 1≤x i^2/δ^2 := (le_div_iff₀ (by positivity : 0<δ^2)).2 (by simpa using hdx)
      calc
        _ = 1*Real.sqrt (x i^2+y i^2) := by ring
        _ ≤ (x i^2/δ^2)*Real.sqrt (x i^2+y i^2) := mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)
        _ = (x i/δ^2)*(x i*Real.sqrt (x i^2+y i^2)) := by ring
        _ ≤ (x i/δ^2)*Real.sqrt (x i^4+y i^4) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).2
#print axioms bounds
end LeanMathProofs.Range1251_1300.N1280
