import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1151_1200.N1192
noncomputable def dist (x y u v : ℝ) : ℝ := Real.sqrt ((x-u)^2+(y-v)^2)
/-- Square A=(6,9),B=(12,6),C=(t,0),D=(3,3). E lies on AB and OD.
Opposite sides of the square are equal as vectors. -/
theorem solution (t ex ey : ℝ) (ht : t-3=12-6)
    (he1 : ey=ex) (he2 : 2*ey=24-ex) :
    dist ex ey 12 6+dist 12 6 t 0+dist t 0 3 3+dist 3 3 ex ey =
     8*Real.sqrt 5+5*Real.sqrt 2 := by
  have h1 : t=9 := by linarith
  have h2 : ex=8 := by linarith
  have h3 : ey=8 := by linarith
  subst t; subst ex; subst ey
  unfold dist
  norm_num
  have h20 : Real.sqrt 20=2*Real.sqrt 5 := by
    rw [show (20:ℝ)=4*5 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4=2 by norm_num]
  have h45 : Real.sqrt 45=3*Real.sqrt 5 := by
    rw [show (45:ℝ)=9*5 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 9=3 by norm_num]
  have h50 : Real.sqrt 50=5*Real.sqrt 2 := by
    rw [show (50:ℝ)=25*2 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 25=5 by norm_num]
  rw [h20,h45,h50]
  ring
#print axioms solution
end LeanMathProofs.Range1151_1200.N1192
