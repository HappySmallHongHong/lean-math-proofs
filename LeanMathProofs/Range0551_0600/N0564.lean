import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/- Bagul, Dhaigude, Thool, DOI10.7153/jmi-2022-16-83,
   Lemma 4 p1248, symmetric ratio monotonicity. -/
namespace LeanMathProofs.Range0551_0600.N0564
open Real Set
private noncomputable def H (t : ℝ) := sin t*cosh t-sinh t*cos t
private theorem Hd (t : ℝ) : HasDerivAt H (2*sin t*sinh t) t := by
  unfold H
  convert ((hasDerivAt_sin t).mul (hasDerivAt_cosh t)).sub ((hasDerivAt_sinh t).mul (hasDerivAt_cos t)) using 1
  ring
private theorem Hpos {x : ℝ} (hx : 0<x) (hxp : x<π/2) : 0<H x := by
  have M : StrictMonoOn H (Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _=>(Hd t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(Hd t).deriv]
      have ht' : t ∈ Ioo 0 (π/2) := by simpa using ht
      exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2,pi_pos])))
        (sinh_pos_iff.mpr ht'.1)
  have h := M (show (0:ℝ)∈Icc 0 (π/2) from ⟨le_rfl,by positivity⟩) ⟨hx.le,hxp.le⟩ hx
  simpa [H] using h
noncomputable def tau (x : ℝ) := sin x/sinh x+sinh x/sin x
theorem solution : StrictMonoOn tau (Ioo 0 (π/2)) := by
  have D (t : ℝ) (ht : t∈Ioo 0 (π/2)) : HasDerivAt tau
      (H t*(sinh t^2-sin t^2)/(sin t*sinh t)^2) t := by
    have hs : 0<sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
    have hh : 0<sinh t := sinh_pos_iff.mpr ht.1
    unfold tau H
    convert ((hasDerivAt_sin t).div (hasDerivAt_sinh t) hh.ne').add
      ((hasDerivAt_sinh t).div (hasDerivAt_sin t) hs.ne') using 1
    field_simp [hs.ne',hh.ne']; ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht=>(D t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(D t ht').deriv]
    have hs : 0<sin t := sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2,pi_pos])
    have hh : sin t<sinh t := (sin_lt ht'.1).trans (self_lt_sinh_iff.mpr ht'.1)
    have hD : 0<sinh t^2-sin t^2 := sub_pos.mpr (pow_lt_pow_left₀ hh hs.le (by norm_num))
    exact div_pos (mul_pos (Hpos ht'.1 ht'.2) hD) (sq_pos_of_pos (mul_pos hs (hs.trans hh)))
#print axioms solution
end LeanMathProofs.Range0551_0600.N0564
