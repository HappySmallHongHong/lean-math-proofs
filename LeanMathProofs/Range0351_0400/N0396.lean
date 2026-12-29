import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/- DOI 10.7153/jmi-2022-16-83, Proposition 5, pp.1252–53. -/
namespace LeanMathProofs.Range0351_0400.N0396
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

theorem solution {x : ℝ} (hx : 0 < x) (_ : x < π / 2) :
    1 - x^2/3 < sin x / sinh x ∧ sin x / sinh x < 1 := by
  let f : ℝ → ℝ := fun t => sin t - sinh t + t^2/3*sinh t
  let g : ℝ → ℝ := fun t => cos t - cosh t + 2*t/3*sinh t + t^2/3*cosh t
  let h : ℝ → ℝ := fun t => -sin t - sinh t/3 + 4*t/3*cosh t + t^2/3*sinh t
  let k : ℝ → ℝ := fun t => cosh t - cos t + 2*t*sinh t + t^2/3*cosh t
  have df (t : ℝ) : HasDerivAt f (g t) t := by unfold f g; convert ((hasDerivAt_sin t).sub (hasDerivAt_sinh t)).add (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_sinh t)) using 1; ring
  have dg (t : ℝ) : HasDerivAt g (h t) t := by unfold g h; convert (((hasDerivAt_cos t).sub (hasDerivAt_cosh t)).add ((((hasDerivAt_id t).const_mul 2).div_const 3).mul (hasDerivAt_sinh t))).add (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_cosh t)) using 1; simp only [id_eq]; ring
  have dh (t : ℝ) : HasDerivAt h (k t) t := by unfold h k; convert (((hasDerivAt_sin t).neg.sub ((hasDerivAt_sinh t).div_const 3)).add ((((hasDerivAt_id t).const_mul 4).div_const 3).mul (hasDerivAt_cosh t))).add (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_sinh t)) using 1; simp only [id_eq]; ring
  have hk (t : ℝ) (ht : 0 < t) : 0 < k t := by
    unfold k
    have hs := sinh_pos_iff.mpr ht
    have hc := one_le_cosh t
    have hd := cos_le_one t
    have hp : 0 < 2*t*sinh t := by positivity
    have hn : 0 ≤ t^2/3*cosh t := by positivity
    linarith
  have hh (t : ℝ) (ht : 0 < t) : 0 < h t :=
    positive_from_derivative ht (by simp [h]) dh (fun z hz _ => hk z hz)
  have hg (t : ℝ) (ht : 0 < t) : 0 < g t :=
    positive_from_derivative ht (by simp [g]) dg (fun z hz _ => hh z hz)
  have hf := positive_from_derivative hx (by simp [f]) df (fun z hz _ => hg z hz)
  have hs := sinh_pos_iff.mpr hx
  constructor
  · apply (lt_div_iff₀ hs).mpr
    dsimp [f] at hf
    linarith
  · apply (div_lt_iff₀ hs).mpr
    rw [one_mul]
    exact (sin_lt hx).trans (self_lt_sinh_iff.mpr hx)
#print axioms solution
end LeanMathProofs.Range0351_0400.N0396
