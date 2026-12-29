import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1279
/-- Theorem 4 of Zhang–Liu–Song, Mathematics 2026, 3023.
Comparison to elliptic Sombor index in ordered edge coordinates. -/
theorem bounds {ι : Type*} (s : Finset ι) (x y : ι→ℝ) (δ Δ : ℝ)
    (hd : 0<δ) (hδ : ∀ i∈s,δ≤x i) (hxy : ∀ i∈s,x i≤y i)
    (hΔ : ∀ i∈s,y i≤Δ) :
    (1/(2*Δ^2))*(∑ i∈s,(x i+y i)*Real.sqrt (x i^2+y i^2)) ≤
       (∑ i∈s, Real.sqrt (x i^2+y i^2)/x i) ∧
    (∑ i∈s, Real.sqrt (x i^2+y i^2)/x i) ≤
        (1/(2*δ^2))*(∑ i∈s,(x i+y i)*Real.sqrt (x i^2+y i^2)) := by
  have hp : ∀ i∈s, (1/(2*Δ^2))*((x i+y i)*Real.sqrt (x i^2+y i^2)) ≤
        Real.sqrt (x i^2+y i^2)/x i ∧
        Real.sqrt (x i^2+y i^2)/x i ≤
        (1/(2*δ^2))*((x i+y i)*Real.sqrt (x i^2+y i^2)) := by
    intro i hi
    have hx : 0<x i := lt_of_lt_of_le hd (hδ i hi)
    have hD : 0<Δ := lt_of_lt_of_le hx ((hxy i hi).trans (hΔ i hi))
    have hy : 0<y i := lt_of_lt_of_le hx (hxy i hi)
    have hL : x i*(x i+y i)≤2*Δ^2 := by
      calc
        _ ≤ Δ*(2*Δ) := mul_le_mul ((hxy i hi).trans (hΔ i hi)) (by linarith [hxy i hi,hΔ i hi]) (by positivity) hD.le
        _ = _ := by ring
    have hU : 2*δ^2≤x i*(x i+y i) := by
      calc
        _ = δ*(2*δ) := by ring
        _ ≤ _ := mul_le_mul (hδ i hi) (by linarith [hδ i hi,hxy i hi]) (by positivity) hx.le
    constructor
    · apply (le_div_iff₀ hx).2
      calc
        _ = (1/(2*Δ^2))*(x i*(x i+y i))*Real.sqrt (x i^2+y i^2) := by ring
        _ ≤ ((1/(2*Δ^2))*(2*Δ^2))*Real.sqrt (x i^2+y i^2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (Real.sqrt_nonneg _)
        _ = _ := by field_simp
    · apply (div_le_iff₀ hx).2
      calc
        _ = ((1/(2*δ^2))*(2*δ^2))*Real.sqrt (x i^2+y i^2) := by field_simp
        _ ≤ (1/(2*δ^2))*(x i*(x i+y i))*Real.sqrt (x i^2+y i^2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by positivity)) (Real.sqrt_nonneg _)
        _ = _ := by ring
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hp i hi).2
#print axioms bounds
end LeanMathProofs.Range1251_1300.N1279
