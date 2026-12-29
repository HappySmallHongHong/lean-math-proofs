import Mathlib
namespace LeanMathProofs.Range1501_1550.N1522
noncomputable def p (y : ℝ) := (1680+840*y+180*y^2+20*y^3+y^4)/(1680-840*y+180*y^2-20*y^3+y^4)
noncomputable def q (y : ℝ) := (120+60*y+12*y^2+y^3)/(120-60*y+12*y^2-y^3)
theorem polynomials_positive (y : ℝ) (h0 : 0≤y) (h1 : y≤1) :
    0<1680-840*y+180*y^2-20*y^3+y^4 ∧
    0<1680+840*y+180*y^2+20*y^3+y^4 ∧
    0<120-60*y+12*y^2-y^3 ∧ 0<120+60*y+12*y^2+y^3 := by
  have hy3 : y^3≤1 := by
    calc y^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ h0 h1 _
         _ = 1 := by norm_num
  have hy3n : 0≤y^3 := by positivity
  have hy4 : 0≤y^4 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg y]
theorem p_deriv (y : ℝ) (h0 : 0≤y) (h1 : y≤1) :
    HasDerivAt (fun t => Real.log (p t)-t)
      (-y^8/((1680-840*y+180*y^2-20*y^3+y^4)*(1680+840*y+180*y^2+20*y^3+y^4))) y := by
  obtain ⟨hA,hB,hC,hD⟩ := polynomials_positive y h0 h1
  have hnum : HasDerivAt (fun t:ℝ => 1680+840*t+180*t^2+20*t^3+t^4)
      (840+360*y+60*y^2+4*y^3) y := by
    convert (((hasDerivAt_const y (1680:ℝ)).add ((hasDerivAt_id y).const_mul 840)).add
      (((hasDerivAt_id y).pow 2).const_mul 180)).add
      (((hasDerivAt_id y).pow 3).const_mul 20) |>.add ((hasDerivAt_id y).pow 4) using 1; simp only [id_eq]; ring
  have hden : HasDerivAt (fun t:ℝ => 1680-840*t+180*t^2-20*t^3+t^4)
      (-840+360*y-60*y^2+4*y^3) y := by
    convert (((hasDerivAt_const y (1680:ℝ)).sub ((hasDerivAt_id y).const_mul 840)).add
      (((hasDerivAt_id y).pow 2).const_mul 180)).sub
      (((hasDerivAt_id y).pow 3).const_mul 20) |>.add ((hasDerivAt_id y).pow 4) using 1; simp only [id_eq]; ring
  have H := (hnum.div hden hA.ne').log (div_ne_zero hB.ne' hA.ne')
  have H' := H.sub (hasDerivAt_id y)
  convert H' using 1
  field_simp [hA.ne',hB.ne']
  ring
theorem q_deriv (y : ℝ) (h0 : 0≤y) (h1 : y≤1) :
    HasDerivAt (fun t => Real.log (q t)-t)
      (y^6/((120-60*y+12*y^2-y^3)*(120+60*y+12*y^2+y^3))) y := by
  obtain ⟨hA,hB,hC,hD⟩ := polynomials_positive y h0 h1
  have hnum : HasDerivAt (fun t:ℝ => 120+60*t+12*t^2+t^3)
      (60+24*y+3*y^2) y := by
    convert (((hasDerivAt_const y (120:ℝ)).add ((hasDerivAt_id y).const_mul 60)).add
      (((hasDerivAt_id y).pow 2).const_mul 12)).add ((hasDerivAt_id y).pow 3) using 1; simp only [id_eq]; ring
  have hden : HasDerivAt (fun t:ℝ => 120-60*t+12*t^2-t^3)
      (-60+24*y-3*y^2) y := by
    convert (((hasDerivAt_const y (120:ℝ)).sub ((hasDerivAt_id y).const_mul 60)).add
      (((hasDerivAt_id y).pow 2).const_mul 12)).sub ((hasDerivAt_id y).pow 3) using 1; simp only [id_eq]; ring
  have H := (hnum.div hden hC.ne').log (div_ne_zero hD.ne' hC.ne')
  have H' := H.sub (hasDerivAt_id y)
  convert H' using 1
  field_simp [hC.ne',hD.ne']
  ring
-- Lemma 3, MIA29 (2026), p404–405.
theorem pade_bounds (y : ℝ) (hy : 0<y) (hy1 : y<1) :
    p y < Real.exp y ∧ Real.exp y < q y := by
  have hp : StrictAntiOn (fun t => Real.log (p t)-t) (Set.Icc (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      exact (p_deriv x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(p_deriv x hx.1.le hx.2.le).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hx.1 _))
        (mul_pos (polynomials_positive x hx.1.le hx.2.le).1 (polynomials_positive x hx.1.le hx.2.le).2.1)
  have hq : StrictMonoOn (fun t => Real.log (q t)-t) (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (q_deriv x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(q_deriv x hx.1.le hx.2.le).deriv]
      exact div_pos (pow_pos hx.1 _)
        (mul_pos (polynomials_positive x hx.1.le hx.2.le).2.2.1 (polynomials_positive x hx.1.le hx.2.le).2.2.2)
  have hP := hp (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show y∈Set.Icc 0 1 from ⟨hy.le,hy1.le⟩) hy
  have hQ := hq (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show y∈Set.Icc 0 1 from ⟨hy.le,hy1.le⟩) hy
  have hp0 : p 0=1 := by norm_num [p]
  have hq0 : q 0=1 := by norm_num [q]
  dsimp at hP hQ
  rw [hp0,Real.log_one,sub_zero] at hP
  rw [hq0,Real.log_one,sub_zero] at hQ
  have hpos := polynomials_positive y hy.le hy1.le
  have pp : 0<p y := div_pos hpos.2.1 hpos.1
  have qp : 0<q y := div_pos hpos.2.2.2 hpos.2.2.1
  constructor
  · rw [← Real.log_lt_log_iff pp (Real.exp_pos y),Real.log_exp]
    linarith
  · rw [← Real.log_lt_log_iff (Real.exp_pos y) qp,Real.log_exp]
    linarith
#print axioms pade_bounds
#print axioms polynomials_positive
#print axioms p_deriv
#print axioms q_deriv
end LeanMathProofs.Range1501_1550.N1522
