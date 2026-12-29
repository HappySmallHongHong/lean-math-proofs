import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1230
/-! CMS COMC 1997 A8. Normalize identical cone heights and capacities to 1.
Upper filled fraction is u³; lower filled fraction 1-(1-v)³ (frustum).
Time t is the fraction of an hour elapsed at constant flow. -/
theorem time_fraction (u v t : ℝ) (hu : 0≤u) (hv : v≤1)
    (upper : u^3=1-t) (lower : 1-(1-v)^3=t) (depth : 2*v=u) :
    u=2/3 ∧ v=1/3 ∧ t=19/27 := by
  have h : u^3=(1-v)^3 := by linarith
  have heq : u=1-v := by
    by_contra hn
    have hfactor : (u-(1-v))*(u^2+u*(1-v)+(1-v)^2)=0 := by nlinarith [h]
    have hpos : 0<u^2+u*(1-v)+(1-v)^2 := by
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      have hmul := mul_nonneg hu (sub_nonneg.mpr hv)
      nlinarith
    rcases mul_eq_zero.mp hfactor with h₁ | h₂
    · exact hn (sub_eq_zero.mp h₁)
    · linarith
  have hu' : u=2/3 := by linarith
  have hv' : v=1/3 := by linarith
  refine ⟨hu',hv',?_⟩
  rw [hu'] at upper
  linarith
#print axioms time_fraction
end LeanMathProofs.Range1201_1250.N1230
