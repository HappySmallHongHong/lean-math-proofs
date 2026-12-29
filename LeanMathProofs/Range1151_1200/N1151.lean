import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Phung–Huy, Mathematical Inequalities & Applications 28(4) 2025,
623–639, doi:10.7153/mia-2025-28-38, Lemma 2.8 p.631.
Exact sign inequality. Independent proof via a monotonic elementary
logarithmic difference and a cubic remainder. -/
namespace LeanMathProofs.Range1151_1200.N1151
open Real Set

noncomputable def g (t : ℝ) : ℝ := t-1/t-2*log t
noncomputable def u (x : ℝ) : ℝ := 2*x/(1+x)
noncomputable def f (x : ℝ) : ℝ :=
  x-1-2*(u x)^(3/2:ℝ)*log (u x)

private theorem g_deriv (t : ℝ) (ht : 0<t) :
    HasDerivAt g ((t-1)^2/t^2) t := by
  have T := hasDerivAt_id t
  have D := (hasDerivAt_const t (1:ℝ)).div T ht.ne'
  have L := (hasDerivAt_const t (2:ℝ)).mul (hasDerivAt_log ht.ne')
  have H := (T.sub D).sub L
  convert H using 1
  norm_num
  field_simp
  ring

private theorem g_mono : MonotoneOn g (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro t ht
    exact (g_deriv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (g_deriv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(g_deriv t ht).deriv]
    positivity

private theorem g_one : g 1=0 := by norm_num [g]

private theorem u_pos (x : ℝ) (hx : 0<x) : 0<u x := by unfold u; positivity
private theorem u_small (x : ℝ) (hx : 0<x) (h : x<1) : u x≤1 := by
  unfold u
  have hp : 0<1+x := by positivity
  rw [div_le_iff₀ hp]
  linarith
private theorem u_large (x : ℝ) (hx : 0<x) (h : 1<x) : 1≤u x := by
  unfold u
  have hp : 0<1+x := by positivity
  rw [le_div_iff₀ hp]
  linarith

private theorem decomposition (x : ℝ) (hx : 0<x) :
    f x = (x-1)^3/(1+x)^2 + 2*(sqrt (u x))^3*g (sqrt (u x)) := by
  let t := sqrt (u x)
  have hu := u_pos x hx
  have ht : 0<t := sqrt_pos.2 hu
  have hsq : t^2=u x := sq_sqrt hu.le
  have hlog : 2*log t=log (u x) := by
    dsimp [t]
    rw [log_sqrt hu.le]
    ring
  have hpow : (u x)^(3/2:ℝ)=t^3 := by
    dsimp [t]
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hu.le]
    congr 1
    norm_num
  have hprod : t^3*(t-1/t)=u x*(u x-1) := by
    rw [← hsq]
    field_simp
    ring
  have hg : t^3*g t=u x*(u x-1)-t^3*log (u x) := by
    calc
      _ = t^3*(t-1/t)-t^3*(2*log t) := by unfold g; ring
      _ = _ := by rw [hprod,hlog]
  have hdelta : x-1-2*u x*(u x-1)=(x-1)^3/(1+x)^2 := by
    unfold u
    have hp : 1+x ≠ 0 := by positivity
    field_simp
    ring
  change f x=(x-1)^3/(1+x)^2+2*t^3*g t
  rw [f,hpow, ← hdelta]
  nlinarith [hg]

theorem sign_below (x : ℝ) (hx : 0<x) (h : x<1) : f x<0 := by
  have hu := u_pos x hx
  have ht : 0<sqrt (u x) := sqrt_pos.2 hu
  have hsmall : sqrt (u x)≤1 := by
    have hh := sqrt_le_sqrt (u_small x hx h)
    simpa using hh
  have hgs : g (sqrt (u x))≤0 := by
    have hm := g_mono (show sqrt (u x) ∈ Ioi 0 from ht) (show (1:ℝ) ∈ Ioi 0 by norm_num) hsmall
    simpa [g_one] using hm
  have hd : (x-1)^3/(1+x)^2<0 := by
    apply div_neg_of_neg_of_pos
    · rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr h)) (sub_neg.mpr h)
    · positivity
  rw [decomposition x hx]
  have hp : 0≤2*(sqrt (u x))^3 := by positivity
  exact add_neg_of_neg_of_nonpos hd (mul_nonpos_of_nonneg_of_nonpos hp hgs)

theorem sign_above (x : ℝ) (h : 1<x) : 0<f x := by
  have hx : 0<x := by linarith
  have hu := u_pos x hx
  have ht : 0<sqrt (u x) := sqrt_pos.2 hu
  have hlarge : 1≤sqrt (u x) := by
    have hh := sqrt_le_sqrt (u_large x hx h)
    simpa using hh
  have hgs : 0≤g (sqrt (u x)) := by
    have hm := g_mono (show (1:ℝ) ∈ Ioi 0 by norm_num) (show sqrt (u x) ∈ Ioi 0 from ht) hlarge
    simpa [g_one] using hm
  have hsub : 0<x-1 := sub_pos.mpr h
  have hd : 0<(x-1)^3/(1+x)^2 := by positivity
  rw [decomposition x hx]
  positivity

theorem lemma_2_8 (x₁ x₂ : ℝ) (h₁ : 0<x₁) (h₂ : x₁<1) (h₃ : 1<x₂) :
    f x₁<0 ∧ 0<f x₂ := ⟨sign_below x₁ h₁ h₂,sign_above x₂ h₃⟩

#print axioms lemma_2_8
end LeanMathProofs.Range1151_1200.N1151
