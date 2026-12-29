import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- DOI 10.7153/mia-2020-23-89, Corollary 3; q>1 case (nontrivial normed space). -/
namespace LeanMathProofs.Range0401_0450.N0437
open Finset Real Set
open scoped BigOperators
theorem solution {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ∃ v : E, v ≠ 0) (q : ℝ) (hq : 1 < q) (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    (∀ x : ι → E, ‖∑ i, x i‖ ^ q ≤ ∑ i, ‖x i‖ ^ q / μ i) ↔
      ∑ i, μ i ^ (1/(q-1)) ≤ 1 := by
  let w : ι → ℝ := fun i => μ i ^ (1/(q-1))
  have hw (i : ι) : 0 < w i := rpow_pos_of_pos (hμ i) _
  have hp (i : ι) : (w i)^q = w i*μ i := by
    dsimp [w]
    rw [← rpow_mul (hμ i).le, show 1 / (q-1)*q = 1/(q-1)+1 by field_simp [sub_ne_zero.mpr (ne_of_gt hq)], rpow_add (hμ i), rpow_one]
  constructor
  · intro H
    obtain ⟨v,hv⟩ := hE
    have hvp : 0 < ‖v‖ ^ q := rpow_pos_of_pos (norm_pos_iff.mpr hv) _
    have h := H (fun i => w i • v)
    rw [← Finset.sum_smul] at h
    have hs : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => (hw i).le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_rpow hs (norm_nonneg v)] at h
    have h' : (∑ i, ‖w i • v‖ ^ q / μ i) = (∑ i, w i) * ‖v‖ ^ q := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw i), mul_rpow (hw i).le (norm_nonneg v), hp]
      field_simp [(hμ i).ne']; ring
    rw [h'] at h
    have h'' := (mul_le_mul_right hvp).mp h
    change ∑ i, w i ≤ 1
    by_cases hs1 : (∑ i, w i) ≤ 1
    · exact hs1
    · have hs2 := rpow_lt_rpow_of_exponent_lt (lt_of_not_ge hs1) hq
      rw [rpow_one] at hs2
      linarith
  · intro H x
    change (∑ i, w i) ≤ 1 at H
    have h := (convexOn_rpow hq.le).map_add_sum_le
      (t := (univ : Finset ι)) (w := w) (p := fun i => ‖x i‖ / w i)
      (v := 1-∑ i, w i) (q := 0)
      (fun i _ => (hw i).le) (by ring)
      (fun i _ => div_nonneg (norm_nonneg _) (hw i).le)
      (sub_nonneg.mpr H) (by simp)
    simp only [smul_eq_mul, mul_zero, zero_add, zero_rpow (by linarith : q ≠ 0)] at h
    have h1 : (∑ i, w i * (‖x i‖ / w i)) = ∑ i, ‖x i‖ := by
      apply sum_congr rfl
      intro i _
      field_simp [(hw i).ne']
    have h2 : (∑ i, w i * (‖x i‖ / w i)^q) = ∑ i, ‖x i‖ ^ q / μ i := by
      apply sum_congr rfl
      intro i _
      rw [div_rpow (norm_nonneg _) (hw i).le, hp]
      field_simp [(hw i).ne',(hμ i).ne']; ring
    rw [h1,h2] at h
    exact (rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (by linarith : 0 ≤ q)).trans h
#print axioms solution
end LeanMathProofs.Range0401_0450.N0437
