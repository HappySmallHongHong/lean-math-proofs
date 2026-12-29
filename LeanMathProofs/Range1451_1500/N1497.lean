import Mathlib
namespace LeanMathProofs.Range1451_1500.N1497
-- Gao Lemma2.3(3), DML17 p8–9; actual derivative and strict monotonicity.
noncomputable def F (x : ℝ) :=
  2*Real.sqrt (x+2)+2/Real.sqrt (x+2) -
  Real.sqrt (2*(x+1))-1/Real.sqrt (2*(x+1))

theorem derivative_positive (x : ℝ) (hx : 1≤x) :
    0 < (x+1)/(Real.sqrt (x+2)*(x+2)) -
      (2*x+1)/(Real.sqrt (2*x+2)*(2*x+2)) := by
  have ha : 0<x+2 := by linarith
  have hb : 0<2*x+2 := by linarith
  have hsa := Real.sqrt_pos_of_pos ha
  have hsb := Real.sqrt_pos_of_pos hb
  have hsqA := Real.sq_sqrt ha.le
  have hsqB := Real.sq_sqrt hb.le
  have hp : 0≤x+1 := by linarith
  have hq : 0≤2*x+1 := by linarith
  have hL : 0≤(x+1)*(Real.sqrt (2*x+2)*(2*x+2)) := by positivity
  have hR : 0≤(2*x+1)*(Real.sqrt (x+2)*(x+2)) := by positivity
  have hid : ((x+1)*(Real.sqrt (2*x+2)*(2*x+2)))^2 -
      ((2*x+1)*(Real.sqrt (x+2)*(x+2)))^2 =
      4*x^5+12*x^4+7*x^3-6*x^2-4*x := by
    calc
      _ = (x+1)^2*(Real.sqrt (2*x+2))^2*(2*x+2)^2 -
          (2*x+1)^2*(Real.sqrt (x+2))^2*(x+2)^2 := by ring
      _ = _ := by rw [hsqA,hsqB];ring
  have hpoly : 0<4*x^5+12*x^4+7*x^3-6*x^2-4*x := by
    have h0 : 0≤x-1 := by linarith
    have h1 : 0≤(x-1)^2 := sq_nonneg _
    have h2 : 0≤(x-1)^3 := by positivity
    have h3 : 0≤(x-1)^4 := by positivity
    have h4 : 0≤(x-1)^5 := by positivity
    nlinarith
  have hcross : (2*x+1)*(Real.sqrt (x+2)*(x+2)) <
      (x+1)*(Real.sqrt (2*x+2)*(2*x+2)) := by nlinarith
  apply sub_pos.mpr
  exact (div_lt_div_iff₀ (mul_pos hsb hb) (mul_pos hsa ha)).mpr hcross

theorem deriv_F (x : ℝ) (hx : 1≤x) :
    HasDerivAt F ((x+1)/(Real.sqrt (x+2)*(x+2)) -
      (2*x+1)/(Real.sqrt (2*x+2)*(2*x+2))) x := by
  have ha : 0<x+2 := by linarith
  have hb : 0<2*(x+1) := by linarith
  have H1 : HasDerivAt (fun t:ℝ=>Real.sqrt (t+2)) (1/(2*Real.sqrt (x+2))) x := by
    convert ((hasDerivAt_id x).add_const 2).sqrt ha.ne' using 1
  have H2 : HasDerivAt (fun t:ℝ=>Real.sqrt (2*(t+1))) (2/(2*Real.sqrt (2*(x+1)))) x := by
    convert (((hasDerivAt_id x).add_const 1).const_mul 2).sqrt hb.ne' using 1
    simp
  have h1 := Real.sqrt_pos_of_pos ha
  have h2 := Real.sqrt_pos_of_pos hb
  have H3 := ((hasDerivAt_const x (2:ℝ)).div H1 h1.ne')
  have H4 := ((hasDerivAt_const x (1:ℝ)).div H2 h2.ne')
  have HH := (((H1.const_mul 2).add H3).sub H2).sub H4
  convert HH using 1
  have hxy : 2*x+2=2*(x+1) := by ring
  rw [hxy]
  let A := Real.sqrt (x+2)
  let B := Real.sqrt (2*(x+1))
  change (x+1)/(A*(x+2))-(2*x+1)/(B*(2*(x+1))) =
    2*(1/(2*A))+(0*A-2*(1/(2*A)))/A^2-2/(2*B)-(0*B-1*(2/(2*B)))/B^2
  have ha2 : A^2=x+2 := Real.sq_sqrt ha.le
  have hb2 : B^2=2*(x+1) := Real.sq_sqrt hb.le
  have ha0 : A≠0 := h1.ne'
  have hb0 : B≠0 := h2.ne'
  rw [← hb2,← ha2]
  have hA : x+1=A^2-1 := by linarith
  have hB : 2*x+1=B^2-1 := by linarith
  rw [hB,hA]
  field_simp [ha0,hb0]
  ring
theorem strict_mono : StrictMonoOn F (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    exact (deriv_F x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(deriv_F x hx.le).deriv]
    exact derivative_positive x hx.le
#print axioms derivative_positive
#print axioms strict_mono
#print axioms deriv_F
end LeanMathProofs.Range1451_1500.N1497
