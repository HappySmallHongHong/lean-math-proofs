import Mathlib
namespace LeanMathProofs.Range1651_1700.N1696
/- Kim and Kim (2016), Eqs 2.1–2.2: nonzero actual values.
Finite arctangent absolute relative error and mean; no zero-actual
extension or empirical robustness claim. -/
open Finset
noncomputable def aape (a f : ℝ) : ℝ := Real.arctan |(a-f)/a|

noncomputable def maape {I : Type*} [Fintype I] (a f : I → ℝ) : ℝ :=
  (∑ i, aape (a i) (f i))/(Fintype.card I:ℝ)

theorem aape_bounds (a f : ℝ) : 0 ≤ aape a f ∧ aape a f < Real.pi/2 := by
  unfold aape
  refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
  simpa using Real.arctan_strictMono.monotone (abs_nonneg ((a-f)/a))

theorem aape_scale (a f s : ℝ) (ha : a≠0) (hs : s≠0) :
    aape (s*a) (s*f) = aape a f := by
  unfold aape
  congr 2
  field_simp
  ring

theorem aape_zero (a f : ℝ) (ha : a≠0) : aape a f=0 ↔ a=f := by
  unfold aape
  rw [← Real.arctan_zero, Real.arctan_injective.eq_iff, abs_eq_zero,
    div_eq_zero_iff, or_iff_left ha, sub_eq_zero]

theorem maape_bounds {I : Type*} [Fintype I] [Nonempty I] (a f : I → ℝ) :
    0 ≤ maape a f ∧ maape a f < Real.pi/2 := by
  classical
  have hc : 0 < (Fintype.card I:ℝ) := by positivity
  unfold maape
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => (aape_bounds _ _).1)) hc.le
  · apply (div_lt_iff₀ hc).mpr
    have h : ∑ i : I, aape (a i) (f i) < ∑ _i : I, Real.pi/2 := by
      apply sum_lt_sum
      · exact fun i _ => (aape_bounds _ _).2.le
      · obtain ⟨i⟩ := ‹Nonempty I›
        exact ⟨i,mem_univ _,(aape_bounds _ _).2⟩
    simpa [mul_comm] using h

theorem aape_scale_order (a f g : ℝ) (h : |(a-f)/a| < |(a-g)/a|) :
    aape a f < aape a g := Real.arctan_strictMono h

#print axioms aape_bounds
#print axioms aape_scale
#print axioms aape_zero
#print axioms maape_bounds
#print axioms aape_scale_order
end LeanMathProofs.Range1651_1700.N1696
