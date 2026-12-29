import Mathlib

/- CMS CLMC2025 C1. First-quadrant angle with (sin x+1)/cos x=4/3 implies (cos x+1)/sin x=7.
   Exact angle-domain and trigonometric identity. Official solution Q11. -/

namespace LeanMathProofs.Range1651_1700.N1653
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem ratio (x : ℝ) (hx : 0<x) (hx2 : x<Real.pi/2)
    (h : (Real.sin x+1)/Real.cos x=4/3) : (Real.cos x+1)/Real.sin x=7 := by
  have hs : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc : 0<Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hx2⟩
  have he := (div_eq_iff (ne_of_gt hc)).mp h
  have ht := Real.sin_sq_add_cos_sq x
  have H : (25*Real.sin x-7)*(Real.sin x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp H with A|A
  · apply (div_eq_iff (ne_of_gt hs)).mpr; linarith
  · linarith

#print axioms ratio
end LeanMathProofs.Range1651_1700.N1653
