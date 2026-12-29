import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-21, Lemma 2.3, p.343. -/
namespace LeanMathProofs.Range0451_0500.N0488
open Real Set
private theorem pos_deriv {f g : ℝ→ℝ} {b : ℝ} (hb : 0<b) (h0 : f 0=0)
    (hd : ∀ x∈Icc 0 b, HasDerivAt f (g x) x) (hp : ∀ x∈Ioo 0 b,0<g x) : 0<f b := by
  have hm : StrictMonoOn f (Icc 0 b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
      (fun x hx=>by rw [interior_Icc] at hx; exact (hd x ⟨hx.1.le,hx.2.le⟩).hasDerivWithinAt)
      (fun x hx=>by rw [interior_Icc] at hx; exact hp x hx)
  have h := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  rwa [h0] at h
private theorem c2 {x : ℝ} (hx : 0<x) : 1-x^2/2<cos x := by
  have h := pos_deriv (f := fun v=>cos v-(1-v^2/2)) (g := fun v=>v-sin v) hx (by simp)
    (fun v _=>by convert (hasDerivAt_cos v).sub ((hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_id v).pow 2).div_const 2)) using 1; simp; ring)
    (fun v hv=>sub_pos.mpr (sin_lt hv.1))
  exact sub_pos.mp h
private theorem s3 {x : ℝ} (hx : 0<x) : x-x^3/6<sin x := by
  have h := pos_deriv (f := fun v=>sin v-(v-v^3/6)) (g := fun v=>cos v-(1-v^2/2)) hx (by simp)
    (fun v _=>by convert (hasDerivAt_sin v).sub ((hasDerivAt_id v).sub (((hasDerivAt_id v).pow 3).div_const 6)) using 1; simp; ring)
    (fun v hv=>sub_pos.mpr (c2 hv.1))
  exact sub_pos.mp h
private theorem c4 {x : ℝ} (hx : 0<x) : cos x<1-x^2/2+x^4/24 := by
  have h := pos_deriv (f := fun v=>1-v^2/2+v^4/24-cos v) (g := fun v=>sin v-(v-v^3/6)) hx (by simp)
    (fun v _=>by convert (((hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_id v).pow 2).div_const 2)).add (((hasDerivAt_id v).pow 4).div_const 24)).sub (hasDerivAt_cos v) using 1; simp; ring)
    (fun v hv=>sub_pos.mpr (s3 hv.1))
  exact sub_pos.mp h
private theorem s5 {x : ℝ} (hx : 0<x) : sin x<x-x^3/6+x^5/120 := by
  have h := pos_deriv (f := fun v=>v-v^3/6+v^5/120-sin v) (g := fun v=>1-v^2/2+v^4/24-cos v) hx (by simp)
    (fun v _=>by convert (((hasDerivAt_id v).sub (((hasDerivAt_id v).pow 3).div_const 6)).add (((hasDerivAt_id v).pow 5).div_const 120)).sub (hasDerivAt_sin v) using 1; simp; ring)
    (fun v hv=>sub_pos.mpr (c4 hv.1))
  exact sub_pos.mp h
private theorem c6 {x : ℝ} (hx : 0<x) : 1-x^2/2+x^4/24-x^6/720<cos x := by
  have h := pos_deriv (f := fun v=>cos v-(1-v^2/2+v^4/24-v^6/720)) (g := fun v=>v-v^3/6+v^5/120-sin v) hx (by simp)
    (fun v _=>by convert (hasDerivAt_cos v).sub ((((hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_id v).pow 2).div_const 2)).add (((hasDerivAt_id v).pow 4).div_const 24)).sub (((hasDerivAt_id v).pow 6).div_const 720)) using 1; simp; ring)
    (fun v hv=>sub_pos.mpr (s5 hv.1))
  exact sub_pos.mp h
theorem solution {x : ℝ} (hx : 0<x) (hπ : x<π/12) :
    tan x<x+x^3/3+2*x^5/15+18*x^7/315 := by
  have hc : 0<cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hx3 : x<1/3 := by linarith [pi_lt_four]
  have hx2 : x^2<1/9 := by nlinarith [mul_pos hx (sub_pos.mpr hx3),sq_nonneg (x-1/3)]
  have hx6 : x^6<1 := pow_lt_one₀ hx.le (by linarith) (by norm_num)
  let P := x+x^3/3+2*x^5/15+18*x^7/315
  have hP : 0<P := by dsimp [P]; positivity
  have H1 := mul_lt_mul_of_pos_left (c6 hx) hP
  have H2 := s5 hx
  have hp : 0<225-1775*x^2+166*x^4-6*x^6 := by nlinarith [show 0≤x^4 by positivity]
  have hpoly : 0<x^7*(225-1775*x^2+166*x^4-6*x^6)/75600 := by positivity
  have he : P*(1-x^2/2+x^4/24-x^6/720)-(x-x^3/6+x^5/120)=x^7*(225-1775*x^2+166*x^4-6*x^6)/75600 := by dsimp [P]; ring
  rw [tan_eq_sin_div_cos]
  apply (div_lt_iff₀ hc).mpr
  change sin x<P*cos x
  have hgap : 0<P*(1-x^2/2+x^4/24-x^6/720)-(x-x^3/6+x^5/120) := by rw [he]; exact hpoly
  exact H2.trans ((sub_pos.mp hgap).trans H1)
#print axioms solution
end LeanMathProofs.Range0451_0500.N0488
