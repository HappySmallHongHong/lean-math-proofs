import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-47, Proposition 2(iv), pp.789–790. -/
namespace LeanMathProofs.Range0351_0400.N0384
open Set Real
noncomputable def gap (t v : ℝ) := (1-v)+v*t - t/((1-v)*t+v)
theorem solution {t : ℝ} (ht : 0 < t) :
    IsGreatest (gap t '' Icc 0 1) ((sqrt t - 1)^2) := by
  have hr : 0 < sqrt t := sqrt_pos.2 ht
  have hsq := sq_sqrt ht.le
  have hden (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 < (1-v)*t+v := by
    by_cases hv1 : v = 1
    · simp [hv1]
    · have hvlt : v < 1 := lt_of_le_of_ne hv.2 hv1
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hvlt) ht) hv.1
  constructor
  · refine ⟨sqrt t/(1+sqrt t), ⟨by positivity, ?_⟩, ?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < 1+sqrt t)).mpr
      linarith
    · unfold gap
      have hd : (1-sqrt t/(1+sqrt t))*t+sqrt t/(1+sqrt t) = sqrt t := by
        field_simp
        nlinarith
      rw [hd]
      field_simp
      nlinarith
  · rintro y ⟨v,hv,rfl⟩
    unfold gap
    have hd := hden v hv
    have he : (sqrt t-1)^2-((1-v)+v*t-t/((1-v)*t+v)) =
        ((1-v)*t+v-sqrt t)^2/((1-v)*t+v) := by
      field_simp
      nlinarith [mul_assoc v (sqrt t) (sqrt t), congrArg (fun z : ℝ => z * ((1-v)*t+v)) hsq]
    have hp : 0 ≤ ((1-v)*t+v-sqrt t)^2/((1-v)*t+v) := by positivity
    linarith
#print axioms solution
end LeanMathProofs.Range0351_0400.N0384
