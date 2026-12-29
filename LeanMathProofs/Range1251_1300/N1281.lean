import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1281
/-- Theorem 3 of Zhang–Liu–Song, Mathematics 2026, 3023.
Ordered degree coordinates are equivalent to the edge sum using min degrees. -/
theorem bounds {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (δ Δ : ℝ)
    (hd : 0<δ) (hδ : ∀ i∈s, δ≤x i) (hxy : ∀ i∈s, x i≤y i)
    (hΔ : ∀ i∈s, y i≤Δ) :
    Real.sqrt 2/Δ^2*(∑ i∈s, x i*y i) ≤ (∑ i∈s, Real.sqrt (x i^2+y i^2)/x i) ∧
      (∑ i∈s, Real.sqrt (x i^2+y i^2)/x i) ≤ Real.sqrt 2/δ^2*(∑ i∈s, x i*y i) := by
  have hp : ∀ i∈s, Real.sqrt 2/Δ^2*(x i*y i) ≤ Real.sqrt (x i^2+y i^2)/x i ∧
      Real.sqrt (x i^2+y i^2)/x i ≤ Real.sqrt 2/δ^2*(x i*y i) := by
    intro i hi
    have hx : 0<x i := lt_of_lt_of_le hd (hδ i hi)
    have hy : 0<y i := lt_of_lt_of_le hx (hxy i hi)
    have hD : 0<Δ := lt_of_lt_of_le hy (hΔ i hi)
    have h2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    have hq := Real.sq_sqrt (show 0≤x i^2+y i^2 by positivity)
    have hp1 : x i^2≤Δ^2 := by nlinarith [hxy i hi,hΔ i hi]
    have hp2 : x i*y i≤Δ^2 := by
      rw [pow_two]; exact mul_le_mul ((hxy i hi).trans (hΔ i hi)) (hΔ i hi) hy.le hD.le
    have hs : Real.sqrt 2*x i ≤ Real.sqrt (x i^2+y i^2) := by
      have h : 0≤Real.sqrt 2*x i := by positivity
      nlinarith [Real.sqrt_nonneg (x i^2+y i^2), mul_nonneg (sub_nonneg.mpr (hxy i hi)) (add_nonneg hx.le hy.le)]
    have hs' : Real.sqrt (x i^2+y i^2) ≤ Real.sqrt 2*y i := by
      have h : 0≤Real.sqrt 2*y i := by positivity
      nlinarith [Real.sqrt_nonneg (x i^2+y i^2), mul_nonneg (sub_nonneg.mpr (hxy i hi)) (add_nonneg hx.le hy.le)]
    constructor
    · have hL : (Real.sqrt 2/Δ^2)*(x i*y i) ≤ Real.sqrt 2 := by
        calc
          _ ≤ (Real.sqrt 2/Δ^2)*Δ^2 := mul_le_mul_of_nonneg_left hp2 (by positivity)
          _ = _ := by field_simp
      exact hL.trans ((le_div_iff₀ hx).2 hs)
    · have hU : Real.sqrt 2*y i/x i ≤ Real.sqrt 2/δ^2*(x i*y i) := by
        apply (div_le_iff₀ hx).2
        have hxx : δ^2≤x i*x i := by
          rw [pow_two]; exact mul_le_mul (hδ i hi) (hδ i hi) hd.le hx.le
        calc
          _ ≤ Real.sqrt 2/δ^2*(x i*x i)*y i := by
            apply mul_le_mul_of_nonneg_right _ hy.le
            calc
              _ = (Real.sqrt 2/δ^2)*δ^2 := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hxx (by positivity)
          _ = _ := by ring
      exact (div_le_div_of_nonneg_right hs' hx.le).trans hU
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).2
#print axioms bounds
end LeanMathProofs.Range1251_1300.N1281
