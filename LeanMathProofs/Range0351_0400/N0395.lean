import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/- DOI 10.7153/jmi-2022-16-83, Theorem 7, p.1253. -/
namespace LeanMathProofs.Range0351_0400.N0395
open Real Set
private theorem positive_from_derivative {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (hp : ∀ t, 0 < t → t < x → 0 < g t) : 0 < f x := by
  have hmono : StrictMonoOn f (Icc 0 x) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hp t ht.1 ht.2)
  have h := hmono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  rwa [h0] at h

theorem solution {x : ℝ} (hx : 0 < x) (hxp : x < π/2) :
    sin x / sinh x < (2+cos x)/(2+cosh x) := by
  let F : ℝ → ℝ := fun t => 2*(sinh t-sin t)-(sin t*cosh t-sinh t*cos t)
  let F1 : ℝ → ℝ := fun t => 2*(cosh t-cos t)-2*sin t*sinh t
  let F2 : ℝ → ℝ := fun t => 2*(sinh t+sin t)-2*(cos t*sinh t+sin t*cosh t)
  let F3 : ℝ → ℝ := fun t => 2*(cosh t+cos t)-4*cos t*cosh t
  let F4 : ℝ → ℝ := fun t => 2*(sinh t-sin t)+4*(sin t*cosh t-cos t*sinh t)
  let G : ℝ → ℝ := fun t => sin t*cosh t-cos t*sinh t
  have dF (t : ℝ) : HasDerivAt F (F1 t) t := by unfold F F1; convert (((hasDerivAt_sinh t).sub (hasDerivAt_sin t)).const_mul 2).sub (((hasDerivAt_sin t).mul (hasDerivAt_cosh t)).sub ((hasDerivAt_sinh t).mul (hasDerivAt_cos t))) using 1; ring
  have dF1 (t : ℝ) : HasDerivAt F1 (F2 t) t := by unfold F1 F2; convert (((hasDerivAt_cosh t).sub (hasDerivAt_cos t)).const_mul 2).sub (((hasDerivAt_sin t).const_mul 2).mul (hasDerivAt_sinh t)) using 1; ring
  have dF2 (t : ℝ) : HasDerivAt F2 (F3 t) t := by unfold F2 F3; convert (((hasDerivAt_sinh t).add (hasDerivAt_sin t)).const_mul 2).sub ((((hasDerivAt_cos t).mul (hasDerivAt_sinh t)).add ((hasDerivAt_sin t).mul (hasDerivAt_cosh t))).const_mul 2) using 1; ring
  have dF3 (t : ℝ) : HasDerivAt F3 (F4 t) t := by unfold F3 F4; convert (((hasDerivAt_cosh t).add (hasDerivAt_cos t)).const_mul 2).sub (((hasDerivAt_cos t).const_mul 4).mul (hasDerivAt_cosh t)) using 1; ring
  have dG (t : ℝ) : HasDerivAt G (2*sin t*sinh t) t := by unfold G; convert ((hasDerivAt_sin t).mul (hasDerivAt_cosh t)).sub ((hasDerivAt_cos t).mul (hasDerivAt_sinh t)) using 1; ring
  have hG (t : ℝ) (ht : 0 < t) (htp : t < π/2) : 0 < G t := by
    apply positive_from_derivative ht (by simp [G]) dG
    intro z hz hzt
    have hs := sin_pos_of_pos_of_lt_pi hz (by linarith [pi_pos] : z < π)
    have hh := sinh_pos_iff.mpr hz
    positivity
  have hp4 (t : ℝ) (ht : 0 < t) (htp : t < π/2) : 0 < F4 t := by
    have h := hG t ht htp
    have hi := (sin_lt ht).trans (self_lt_sinh_iff.mpr ht)
    unfold F4
    dsimp [G] at h
    linarith
  have hp3 (t : ℝ) (ht : 0 < t) (htp : t < π/2) : 0 < F3 t :=
    positive_from_derivative ht (by norm_num [F3]) dF3 (fun z hz hzt => hp4 z hz (hzt.trans htp))
  have hp2 (t : ℝ) (ht : 0 < t) (htp : t < π/2) : 0 < F2 t :=
    positive_from_derivative ht (by simp [F2]) dF2 (fun z hz hzt => hp3 z hz (hzt.trans htp))
  have hp1 (t : ℝ) (ht : 0 < t) (htp : t < π/2) : 0 < F1 t :=
    positive_from_derivative ht (by simp [F1]) dF1 (fun z hz hzt => hp2 z hz (hzt.trans htp))
  have hp := positive_from_derivative hx (by simp [F]) dF (fun z hz hzt => hp1 z hz (hzt.trans hxp))
  have hs := sinh_pos_iff.mpr hx
  have hc := one_le_cosh x
  have hd : 0 < 2+cosh x := by linarith
  apply (div_lt_div_iff₀ hs hd).2
  dsimp [F] at hp
  linarith
#print axioms solution
end LeanMathProofs.Range0351_0400.N0395
