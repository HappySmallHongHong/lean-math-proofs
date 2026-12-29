import Mathlib
namespace LeanMathProofs.Range1651_1700.N1698
/- Groeneveld–Meeden (1984), finite sample formulation:
given deviations from stipulated median, positive absolute sum.
For discrete data the extremal equality conditions are exact. -/
open Finset
noncomputable def skew {I : Type*} [Fintype I] (d : I → ℝ) : ℝ :=
  (∑ i, d i)/(∑ i, |d i|)

theorem skew_bounds {I : Type*} [Fintype I] (d : I → ℝ)
    (h : 0 < ∑ i, |d i|) : -1 ≤ skew d ∧ skew d ≤ 1 := by
  unfold skew
  constructor
  · apply (le_div_iff₀ h).mpr
    simpa using (sum_le_sum (fun i (_ : i ∈ univ) => (show -|d i| ≤ d i by linarith [neg_le_abs (d i)])))
  · apply (div_le_iff₀ h).mpr
    simpa using (sum_le_sum (fun i (_ : i ∈ univ) => le_abs_self (d i)))

theorem skew_upper_equality {I : Type*} [Fintype I] (d : I → ℝ)
    (h : 0 < ∑ i, |d i|) : skew d=1 ↔ ∀ i, 0≤d i := by
  classical
  unfold skew
  rw [div_eq_iff (ne_of_gt h), one_mul]
  constructor
  · intro he i
    have hz : ∑ j : I, (|d j|-d j)=0 := by rw [sum_sub_distrib,he,sub_self]
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le_abs_self (d j)))).mp hz i (mem_univ i)
    exact abs_eq_self.mp (sub_eq_zero.mp hi)
  · intro he
    simp [abs_of_nonneg (he _)]

theorem skew_reflection {I : Type*} [Fintype I] (d : I → ℝ) :
    skew (fun i => -d i) = -skew d := by
  unfold skew
  simp [sum_neg_distrib,neg_div]

theorem skew_positive_scale {I : Type*} [Fintype I] (d : I → ℝ)
    (a : ℝ) (ha : 0<a) (h : 0 < ∑ i, |d i|) :
    skew (fun i => a*d i)=skew d := by
  unfold skew
  simp only [abs_mul,abs_of_pos ha,← mul_sum]
  field_simp
  ring

theorem skew_lower_equality {I : Type*} [Fintype I] (d : I → ℝ)
    (h : 0 < ∑ i, |d i|) : skew d = -1 ↔ ∀ i, d i ≤ 0 := by
  have hh : 0 < ∑ i, |-d i| := by simpa using h
  have he := skew_upper_equality (fun i => -d i) hh
  rw [skew_reflection] at he
  constructor
  · intro hd
    have hp : -skew d = 1 := by rw [hd]; norm_num
    exact fun i => neg_nonneg.mp (he.mp hp i)
  · intro hd
    have hp := he.mpr (fun i => neg_nonneg.mpr (hd i))
    linarith

#print axioms skew_lower_equality
#print axioms skew_bounds
#print axioms skew_upper_equality
#print axioms skew_reflection
#print axioms skew_positive_scale
end LeanMathProofs.Range1651_1700.N1698
