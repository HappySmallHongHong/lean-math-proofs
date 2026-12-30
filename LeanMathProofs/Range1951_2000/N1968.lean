import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1968
open BigOperators

/-! HMMT Nov 2026 Team Q9. Exact radical system over reals. -/
theorem sum_value (x y z:ℝ)
 (hx:x+y-Real.sqrt (z^2+1) = -5)
 (hy:y+z-Real.sqrt (x^2+1) = 0)
 (hz:z+x-Real.sqrt (y^2+1) = 5) :
 x+y+z=(Real.sqrt 38+3*Real.sqrt 2)/2 := by
 let s:=x+y+z
 have hp (t:ℝ) : 0<t+Real.sqrt (t^2+1) := by
  have h:=Real.sq_sqrt (show 0≤t^2+1 from by positivity)
  have h':=Real.sqrt_nonneg (t^2+1)
  by_contra hh
  nlinarith only [h,mul_nonneg (show 0≤ -t-Real.sqrt (t^2+1) from by linarith) (show 0≤ -t+Real.sqrt (t^2+1) from by linarith)]
 have hs:s>5 := by dsimp [s];linarith [hp y]
 have ex:2*s*x=s^2-1 := by
  have h:=Real.sq_sqrt (show 0≤x^2+1 from by positivity)
  have e:Real.sqrt (x^2+1)=s-x := by dsimp [s];linarith
  rw [e] at h
  nlinarith only [h]
 have ey:2*(s-5)*y=(s-5)^2-1 := by
  have h:=Real.sq_sqrt (show 0≤y^2+1 from by positivity)
  have e:Real.sqrt (y^2+1)=s-5-y := by dsimp [s];linarith
  rw [e] at h
  nlinarith only [h]
 have ez:2*(s+5)*z=(s+5)^2-1 := by
  have h:=Real.sq_sqrt (show 0≤z^2+1 from by positivity)
  have e:Real.sqrt (z^2+1)=s+5-z := by dsimp [s];linarith
  rw [e] at h
  nlinarith only [h]
 have ep:s^4-28*s^2+25=0 := by
  have e:x+y+z=s := rfl
  linear_combination -((s-5)*(s+5))*ex - s*(s+5)*ey - s*(s-5)*ez + 2*s*(s-5)*(s+5)*e
 have h19:=Real.sq_sqrt (by norm_num: (0:ℝ)≤19)
 have h19p:=Real.sqrt_nonneg 19
 have hf:(s^2-14-3*Real.sqrt 19)*(s^2-14+3*Real.sqrt 19)=0 := by linear_combination ep - 9*h19
 have hplus:s^2-14+3*Real.sqrt 19>0 := by nlinarith only [hs,h19p,sq_nonneg (s-5)]
 have heq:s^2=14+3*Real.sqrt 19 := by
  rcases mul_eq_zero.mp hf with h|h
  · linarith
  · linarith
 have h38:=Real.sq_sqrt (by norm_num:(0:ℝ)≤38)
 have h2:=Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
 have hr:Real.sqrt 38*Real.sqrt 2=2*Real.sqrt 19 := by
  rw [← Real.sqrt_mul (by norm_num: (0:ℝ)≤38)]
  rw [show (38:ℝ)*2=4*19 from by norm_num,Real.sqrt_mul (by norm_num:(0:ℝ)≤4)]
  norm_num
 have hR:0≤(Real.sqrt 38+3*Real.sqrt 2)/2 := by positivity
 have hsq:s^2=((Real.sqrt 38+3*Real.sqrt 2)/2)^2 := by linear_combination heq - (1/4:ℝ)*h38 - (9/4:ℝ)*h2 - (3/2:ℝ)*hr
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
 · exact h
 · exfalso
   have hneg : s≤0 := by rw [h];exact neg_nonpos.mpr hR
   exact (not_lt_of_ge hneg) (lt_trans (by norm_num : (0:ℝ)<5) hs)
#print axioms sum_value
end LeanMathProofs.Range1951_2000.N1968
