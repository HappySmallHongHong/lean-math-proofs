import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
/- DOI 10.7153/jmi-2025-19-79, Lemma 2.3 p.1229; coefficient definitions p.1226. -/
namespace LeanMathProofs.Range0451_0500.N0490
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
open Real Set
noncomputable def R (k : ℝ) := 1/(4*k)-1/(64*(k-1))-1/(128*(k-2))-251/(49152*(k-3))-123/(32768*(k-4))
noncomputable def R1 (k : ℝ) := R (k-1)/4+7*R (k-2)/64+13*R (k-3)/192+791*R (k-4)/16384
private theorem rational_bound {k : ℝ} (hk : 9≤k) : 50/(157*k)<R k+R1 k := by
  let q := k-9
  have hq : 0≤q := by dsimp [q]; linarith
  let P := 2062091369*q^8+148161407970*q^7+3211714903014*q^6+33266162702196*q^5+
    189568919962425*q^4+618735541254570*q^3+1131999872381176*q^2+1053723638747904*q+375547942411776
  let D := 758598598656*k*(k-8)*(k-7)*(k-6)*(k-5)*(k-4)*(k-3)*(k-2)*(k-1)
  have hp : 0<P := by dsimp [P]; positivity
  have h0 : 0<k := by linarith
  have h1 : 0<k-1 := by linarith
  have h2 : 0<k-2 := by linarith
  have h3 : 0<k-3 := by linarith
  have h4 : 0<k-4 := by linarith
  have h5 : 0<k-5 := by linarith
  have h6 : 0<k-6 := by linarith
  have h7 : 0<k-7 := by linarith
  have h8 : 0<k-8 := by linarith
  have hD : 0<D := by dsimp [D]; positivity
  have hcombine : R k+R1 k=1/(4*k)+3/(64*(k-1))+1/(64*(k-2))+401/(49152*(k-3))+
      21/(4096*(k-4))-4373/(1572864*(k-5))-10697/(9437184*(k-6))-
      403213/(805306368*(k-7))-97293/(536870912*(k-8)) := by
    unfold R1 R
    rw [show k-1-1=k-2 by ring,show k-1-2=k-3 by ring,show k-1-3=k-4 by ring,show k-1-4=k-5 by ring,
      show k-2-1=k-3 by ring,show k-2-2=k-4 by ring,show k-2-3=k-5 by ring,show k-2-4=k-6 by ring,
      show k-3-1=k-4 by ring,show k-3-2=k-5 by ring,show k-3-3=k-6 by ring,show k-3-4=k-7 by ring,
      show k-4-1=k-5 by ring,show k-4-2=k-6 by ring,show k-4-3=k-7 by ring,show k-4-4=k-8 by ring]
    simp only [div_mul_eq_div_div]
    ring
  have he : R k+R1 k-50/(157*k)=P/D := by
    rw [hcombine]
    dsimp [P,D,q]
    simp only [div_mul_eq_div_div]
    field_simp [h0.ne',h1.ne',h2.ne',h3.ne',h4.ne',h5.ne',h6.ne',h7.ne',h8.ne']
    ring
  have h := div_pos hp hD
  rw [← he] at h
  linarith
theorem solution {k : ℝ} (hk : 9≤k) :
    Gamma (k+1/2)^2/(Gamma (1/2)^2*Gamma (k+1)^2)<R k+R1 k := by
  have h0 : 0<k := by linarith
  have h1 : 0<k+1 := by linarith
  have hh : 0<k+1/2 := by linarith
  have g0 := Gamma_pos_of_pos h0
  have g1 := Gamma_pos_of_pos h1
  have gh := Gamma_pos_of_pos hh
  have H := convexOn_log_Gamma.2 (show k∈Ioi 0 from h0) (show k+1∈Ioi 0 from h1)
    (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [Function.comp_apply,smul_eq_mul] at H
  rw [show (1/2:ℝ)*k+1/2*(k+1)=k+1/2 by ring] at H
  have Hlog : log (Gamma (k+1/2)^2)≤log (Gamma k*Gamma (k+1)) := by
    rw [log_pow,log_mul g0.ne' g1.ne']
    push_cast
    linarith
  have Hg := (log_le_log_iff (by positivity) (mul_pos g0 g1)).mp Hlog
  have Hgamma : Gamma (k+1)=k*Gamma k := Gamma_add_one h0.ne'
  have hg : Gamma (k+1/2)^2/(Gamma (1/2)^2*Gamma (k+1)^2)≤1/(π*k) := by
    rw [Gamma_one_half_eq,sq_sqrt pi_pos.le]
    apply (div_le_div_iff₀ (by positivity) (mul_pos pi_pos h0)).mpr
    rw [Hgamma] at Hg ⊢
    have hmul := mul_le_mul_of_nonneg_right Hg (show 0≤π*k by positivity)
    nlinarith
  have hp : 1/(π*k)<50/(157*k) := by
    apply (div_lt_div_iff₀ (mul_pos pi_pos h0) (by positivity)).mpr
    have h := mul_lt_mul_of_pos_right pi_gt_d2 h0
    linarith
  exact hg.trans_lt (hp.trans (rational_bound hk))
#print axioms solution
end LeanMathProofs.Range0451_0500.N0490
