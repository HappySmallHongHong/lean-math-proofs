import Mathlib
namespace LeanMathProofs.Range1651_1700.N1695
/- Hyndman and Koehler (2006), MASE: test mean absolute error
divided by in-sample naive mean absolute consecutive difference.
Positive denominator and nonempty sample explicit. -/
open Finset
noncomputable def meanAbs {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, |f i|)/(Fintype.card I:ℝ)

noncomputable def mase {I J : Type*} [Fintype I] [Fintype J]
    (errors : I → ℝ) (naive : J → ℝ) : ℝ := meanAbs errors / meanAbs naive

theorem meanAbs_scaled {I : Type*} [Fintype I] (f : I → ℝ) (a : ℝ) :
    meanAbs (fun i => a*f i) = |a| * meanAbs f := by
  unfold meanAbs
  simp only [abs_mul, ← mul_sum]
  ring

theorem mase_affine_scale {I J : Type*} [Fintype I] [Fintype J]
    (e : I → ℝ) (d : J → ℝ) (a : ℝ) (ha : a≠0) :
    mase (fun i => a*e i) (fun j => a*d j) = mase e d := by
  unfold mase
  rw [meanAbs_scaled, meanAbs_scaled]
  have h : |a|≠0 := abs_ne_zero.mpr ha
  by_cases hd : meanAbs d = 0
  · simp [hd]
  · field_simp [h,hd]; ring

theorem affine_naive_difference (a b u v : ℝ) :
    (a*v+b)-(a*u+b)=a*(v-u) := by ring

theorem mase_perfect {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (e : I → ℝ) (d : J → ℝ) (hd : 0 < meanAbs d) :
    mase e d = 0 ↔ ∀ i, e i=0 := by
  classical
  unfold mase meanAbs at *
  have hc : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h i
    have hs : (∑ i, |e i|)=0 := by
      rcases div_eq_zero_iff.mp h with h|h
      · exact (div_eq_zero_iff.mp h).resolve_right hc
      · exact False.elim ((ne_of_gt hd) h)
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (e j))).mp hs i (mem_univ i))
  · intro h
    simp [h]

theorem mase_unit_example : mase (fun _ : Fin 1 => (1:ℝ)) (fun _ : Fin 1 => (2:ℝ)) = 1/2 := by
  norm_num [mase,meanAbs]

theorem below_naive_benchmark {I J : Type*} [Fintype I] [Fintype J]
    (e : I → ℝ) (d : J → ℝ) (hd : 0 < meanAbs d) :
    mase e d < 1 ↔ meanAbs e < meanAbs d := by
  unfold mase
  rw [div_lt_iff₀ hd, one_mul]

#print axioms below_naive_benchmark
#print axioms meanAbs_scaled
#print axioms mase_affine_scale
#print axioms affine_naive_difference
#print axioms mase_perfect
#print axioms mase_unit_example
end LeanMathProofs.Range1651_1700.N1695
