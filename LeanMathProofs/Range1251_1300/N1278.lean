import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1278
/-- Zhang–Liu–Song, Mathematics 2026, 3023, Theorem 2.
Finite edge-indexed degrees are positive and ordered by endpoint.
Independent of graph realization, this is the exact stronger sum bound. -/
theorem bounds {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (δ Δ : ℝ)
    (hd : 0<δ) (hδ : ∀ i ∈ s, δ≤x i)
    (hxy : ∀ i ∈ s, x i≤y i) (hΔ : ∀ i ∈ s, y i≤Δ) :
    Real.sqrt 2 * (s.card:ℝ) + (∑ i ∈ s, (y i-x i))/(Real.sqrt 2*Δ) ≤
    ∑ i ∈ s, Real.sqrt (1+(y i/x i)^2) ∧
    (∑ i ∈ s, Real.sqrt (1+(y i/x i)^2)) ≤
      Real.sqrt 2*(s.card:ℝ) + (∑ i ∈ s, (y i-x i))/δ := by
  have h2 : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hlow : ∀ i∈s, Real.sqrt 2+(y i-x i)/(Real.sqrt 2*Δ)≤Real.sqrt (1+(y i/x i)^2) := by
    intro i hi
    have hx : 0<x i := lt_of_lt_of_le hd (hδ i hi)
    have hD : 0<Δ := lt_of_lt_of_le hx ((hxy i hi).trans (hΔ i hi))
    have ht : 1≤y i/x i := (le_div_iff₀ hx).2 (by simpa using hxy i hi)
    have hs : 0≤Real.sqrt (1+(y i/x i)^2) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (show 0≤1+(y i/x i)^2 by positivity)
    have hL : 0≤Real.sqrt 2+(y i/x i-1)/Real.sqrt 2 := add_nonneg h2.le (div_nonneg (sub_nonneg.mpr ht) h2.le)
    have hbound : Real.sqrt 2+(y i/x i-1)/Real.sqrt 2 ≤ Real.sqrt (1+(y i/x i)^2) := by
      have hprod : (Real.sqrt 2+(y i/x i-1)/Real.sqrt 2)*Real.sqrt 2 = 2+(y i/x i-1) := by
        rw [add_mul,div_mul_cancel₀ _ h2.ne', ←pow_two,h2sq]
      have hsq' : (Real.sqrt 2+(y i/x i-1)/Real.sqrt 2)^2 ≤ 1+(y i/x i)^2 := by
        nlinarith [sq_nonneg (y i/x i-1), congrArg (fun z : ℝ => z^2) hprod]
      nlinarith
    have hh : (y i-x i)/(Real.sqrt 2*Δ)≤(y i/x i-1)/Real.sqrt 2 := by
      have hratio : (y i-x i)/Δ ≤ (y i-x i)/x i :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (hxy i hi)) hx ((hxy i hi).trans (hΔ i hi))
      have hratio' : (y i-x i)/x i=y i/x i-1 := by field_simp
      rw [hratio'] at hratio
      rw [mul_comm,←div_div]; exact div_le_div_of_nonneg_right hratio h2.le
    linarith
  have hup : ∀ i∈s, Real.sqrt (1+(y i/x i)^2) ≤ Real.sqrt 2+(y i-x i)/δ := by
    intro i hi
    have hx : 0<x i := lt_of_lt_of_le hd (hδ i hi)
    have ht : 1≤y i/x i := (le_div_iff₀ hx).2 (by simpa using hxy i hi)
    have h2one : 1≤Real.sqrt 2 := by nlinarith
    have hs : 0≤Real.sqrt (1+(y i/x i)^2) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (show 0≤1+(y i/x i)^2 by positivity)
    have hR : 0≤Real.sqrt 2+(y i/x i-1) := add_nonneg h2.le (sub_nonneg.mpr ht)
    have hh : Real.sqrt (1+(y i/x i)^2)≤Real.sqrt 2+(y i/x i-1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2one) (sub_nonneg.mpr ht)]
    have hr : (y i-x i)/x i ≤ (y i-x i)/δ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (hxy i hi)) hd (hδ i hi)
    have hr' : (y i-x i)/x i=y i/x i-1 := by field_simp
    rw [hr'] at hr
    linarith
  constructor
  · have hh := Finset.sum_le_sum hlow
    rw [Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, ←Finset.sum_div] at hh
    simpa [mul_comm] using hh
  · have hh := Finset.sum_le_sum hup
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_div] at hh
    simpa [mul_comm] using hh
#print axioms bounds
end LeanMathProofs.Range1251_1300.N1278
