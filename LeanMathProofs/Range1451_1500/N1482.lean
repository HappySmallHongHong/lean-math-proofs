import Mathlib

namespace LeanMathProofs.Range1451_1500.N1482

-- Coordinates relative to M; C=(-60,0). Mouse velocity in (a) is east 7/2,
-- north 7*sqrt(3)/2. The cat intercepts iff its travel distance is 13t.
theorem catch_time (t : ℝ) (ht : 0<t) :
    (60+7*t/2)^2+(7*Real.sqrt 3*t/2)^2=(13*t)^2 ↔ t=15/2 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have ht2 := congrArg (fun q : ℝ => q*t^2) hs
  constructor
  · intro h
    have h0 : (2*t-15)*(t+4)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h0|h0 <;> linarith
  · rintro rfl; nlinarith
theorem interception_circle (x y t : ℝ)
    (hm : x^2+y^2=(7*t)^2)
    (hc : (x+60)^2+y^2=(13*t)^2) :
    (x-49/2)^2+y^2=(91/2)^2 := by nlinarith
-- Opposite directions u and -u, measured from M along unit vector (u,v).
theorem opposite_paths (u v d1 d2 : ℝ) (hunit : u^2+v^2=1)
    (h1 : 0<d1) (h2 : 0<d2)
    (hc1 : (d1*u-49/2)^2+(d1*v)^2=(91/2)^2)
    (hc2 : (-d2*u-49/2)^2+(-d2*v)^2=(91/2)^2) :
    14*Real.sqrt 30≤d1+d2 := by
  have hunit1 := congrArg (fun q : ℝ => q*d1^2) hunit
  have hunit2 := congrArg (fun q : ℝ => q*d2^2) hunit
  have ha : d1^2-49*d1*u-1470=0 := by nlinarith
  have hb : d2^2+49*d2*u-1470=0 := by nlinarith
  have hprod : (d1+d2)*(d1*d2-1470)=0 := by linear_combination d2*ha+d1*hb
  have hp : d1*d2=1470 := by
    rcases mul_eq_zero.mp hprod with hp|hp <;> linarith
  have hs : (Real.sqrt 30)^2=30 := Real.sq_sqrt (by norm_num)
  have hnon := Real.sqrt_nonneg 30
  by_contra hn
  have hlt : d1+d2<14*Real.sqrt 30 := lt_of_not_ge hn
  have hm := mul_pos (sub_pos.mpr hlt) (show 0<14*Real.sqrt 30+d1+d2 by linarith)
  nlinarith [sq_nonneg (d1-d2)]

#print axioms catch_time
#print axioms interception_circle
#print axioms opposite_paths

end LeanMathProofs.Range1451_1500.N1482
