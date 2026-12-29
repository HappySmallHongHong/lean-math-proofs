import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-21, Lemma 2.2, p.342. -/
namespace LeanMathProofs.Range0451_0500.N0487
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
private theorem dt {x : ℝ} (hx : 0≤x) (hπ : x<π/2) :
    HasDerivAt tan (1+tan x^2) x := by
  have hc : 0<cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hπ⟩
  convert hasDerivAt_tan hc.ne' using 1
  rw [tan_eq_sin_div_cos]
  field_simp

private theorem positiveTan {x : ℝ} (hx : 0<x) (hπ : x<π/2) : 0<tan x := by
  rw [tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hπ⟩)
private theorem lower1 {x : ℝ} (hx : 0<x) (hπ : x<π/2) : x<tan x := by
  have h := pos_deriv (f := fun v=>tan v-v) (g := fun v=>tan v^2) hx (by simp)
    (fun v hv=>by convert (dt hv.1 (hv.2.trans_lt hπ)).sub (hasDerivAt_id v) using 1; simp)
    (fun v hv=>sq_pos_of_pos (positiveTan hv.1 (hv.2.trans hπ)))
  exact sub_pos.mp h
private theorem lower3 {x : ℝ} (hx : 0<x) (hπ : x<π/2) : x+x^3/3<tan x := by
  have h := pos_deriv (f := fun v=>tan v-(v+v^3/3)) (g := fun v=>tan v^2-v^2) hx (by simp)
    (fun v hv=>by convert (dt hv.1 (hv.2.trans_lt hπ)).sub ((hasDerivAt_id v).add (((hasDerivAt_id v).pow 3).div_const 3)) using 1; simp)
    (fun v hv=>sub_pos.mpr (pow_lt_pow_left₀ (lower1 hv.1 (hv.2.trans hπ)) hv.1.le (by norm_num : (2:ℕ)≠0)))
  exact sub_pos.mp h
private theorem lower5 {x : ℝ} (hx : 0<x) (hπ : x<π/2) : x+x^3/3+2*x^5/15<tan x := by
  have h := pos_deriv (f := fun v=>tan v-(v+v^3/3+2*v^5/15))
    (g := fun v=>tan v^2-v^2-2*v^4/3) hx (by simp)
    (fun v hv=>by convert (dt hv.1 (hv.2.trans_lt hπ)).sub (((hasDerivAt_id v).add (((hasDerivAt_id v).pow 3).div_const 3)).add ((((hasDerivAt_id v).pow 5).const_mul 2).div_const 15)) using 1; simp; ring)
    (fun v hv=>by
      have hV := hv.1
      have H := pow_lt_pow_left₀ (lower3 hv.1 (hv.2.trans hπ)) (show 0≤v+v^3/3 by positivity) (by norm_num : (2:ℕ)≠0)
      nlinarith [show 0≤v^6 by positivity])
  exact sub_pos.mp h
private theorem lower7 {x : ℝ} (hx : 0<x) (hπ : x<π/2) : x+x^3/3+2*x^5/15+17*x^7/315<tan x := by
  have h := pos_deriv (f := fun v=>tan v-(v+v^3/3+2*v^5/15+17*v^7/315))
    (g := fun v=>tan v^2-v^2-2*v^4/3-17*v^6/45) hx (by simp)
    (fun v hv=>by convert (dt hv.1 (hv.2.trans_lt hπ)).sub ((((hasDerivAt_id v).add (((hasDerivAt_id v).pow 3).div_const 3)).add ((((hasDerivAt_id v).pow 5).const_mul 2).div_const 15)).add ((((hasDerivAt_id v).pow 7).const_mul 17).div_const 315)) using 1; simp; ring)
    (fun v hv=>by
      have hV := hv.1
      have H := pow_lt_pow_left₀ (lower5 hv.1 (hv.2.trans hπ)) (show 0≤v+v^3/3+2*v^5/15 by positivity) (by norm_num : (2:ℕ)≠0)
      nlinarith [show 0≤v^8 by positivity, show 0≤v^10 by positivity])
  exact sub_pos.mp h
theorem solution {x : ℝ} (hx : 0<x) (hπ : x<π/2) :
    cos x<exp (-x^2/2-x^4/12-x^6/45-17*x^8/2520) := by
  have h := pos_deriv (f := fun v=> -v^2/2-v^4/12-v^6/45-17*v^8/2520-log (cos v))
    (g := fun v=>tan v-(v+v^3/3+2*v^5/15+17*v^7/315)) hx (by simp)
    (fun v hv=>by
      have hc : 0<cos v := cos_pos_of_mem_Ioo ⟨by linarith [hv.1,pi_pos],hv.2.trans_lt hπ⟩
      convert (((((hasDerivAt_id v).pow 2).neg.div_const 2).sub (((hasDerivAt_id v).pow 4).div_const 12)).sub (((hasDerivAt_id v).pow 6).div_const 45)).sub ((((hasDerivAt_id v).pow 8).const_mul 17).div_const 2520) |>.sub ((hasDerivAt_cos v).log hc.ne') using 1
      simp only [id_eq,tan_eq_sin_div_cos]
      ring)
    (fun v hv=>sub_pos.mpr (lower7 hv.1 (hv.2.trans hπ)))
  exact (log_lt_iff_lt_exp (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hπ⟩)).mp (by linarith)
#print axioms solution
end LeanMathProofs.Range0451_0500.N0487
