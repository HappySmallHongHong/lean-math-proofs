import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1236
/-! CMS COMC 1998 B2. D=(0,0), A=(0,h), B=(w,h), C=(w,0),
X=(x,h), Y=(w,y). The three corner triangle areas are 5,4,3.
The desired triangle occupies the remaining area of the rectangle. -/
theorem area (w h x y : ℝ) (hx : x<w) (hh : 0<h)
    (a1 : x*h=10) (a2 : (w-x)*(h-y)=8) (a3 : w*y=6) :
    w*h-12=2*Real.sqrt 21 := by
  have sgt : 10<w*h := by nlinarith [mul_pos (sub_pos.mpr hx) hh]
  have hxy : (w*h)*(x*y)=60 := calc
     _ = (x*h)*(w*y) := by ring
     _ = 60 := by rw [a1,a3]; norm_num
  have hsum : w*h+x*y=24 := by nlinarith only [a1,a2,a3]
  have hs : (w*h-12)^2=84 := by
    have heq : (w*h)*(w*h+x*y)=24*(w*h) := by rw [hsum]; ring
    nlinarith only [heq, hxy]
  have hpos : 0≤w*h-12 := by
    by_contra hneg
    have hb : w*h-12<0 := lt_of_not_ge hneg
    have ha : 0<((w*h-12)+2)*(2-(w*h-12)) := by
      apply mul_pos <;> linarith
    nlinarith only [ha,hs]
  have sqr := Real.sq_sqrt (show (0:ℝ)≤21 by norm_num)
  have hsqrt := Real.sqrt_nonneg 21
  have heq : (w*h-12-2*Real.sqrt 21)*(w*h-12+2*Real.sqrt 21)=0 := by nlinarith only [hs,sqr]
  rcases mul_eq_zero.mp heq with h0 | h0
  · linarith
  · have hz : 0<Real.sqrt 21 := Real.sqrt_pos.2 (by norm_num)
    linarith
#print axioms area
end LeanMathProofs.Range1201_1250.N1236
