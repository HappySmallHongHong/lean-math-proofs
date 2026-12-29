import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Milev and Milev (2016), Lemma 1.1 and Eq. (3). https://files.ele-math.com/articles/jmi-10-94.pdf -/
namespace LeanMathProofs.Range0251_0300.N0259
noncomputable def w1 (x y z : ℝ) := x*y^3+y*z^3+z*x^3-x*y*z*(x+y+z)
noncomputable def w2 (x y z : ℝ) := x^2*y^2+y^2*z^2+z^2*x^2-x*y*z*(x+y+z)
noncomputable def w3 (x y z : ℝ) := x^3*y+y^3*z+z^3*x-x*y*z*(x+y+z)
noncomputable def w4 (x y z : ℝ) := x^4+y^4+z^4-x*y*z*(x+y+z)
theorem gap (a b c x y z : ℝ) :
    let p := -(2*a+b)/3
    let q := -(a+2*b)/3
    let u := x^2-z^2-p*x*y+(p-q)*x*z+q*y*z
    let v := y^2-z^2-q*x*y+(q-p)*y*z+p*x*z
    w4 x y z+a*w3 x y z+b*w1 x y z+c*w2 x y z =
    u^2-u*v+v^2+(c-((a^2+a*b+b^2)/3-1))*w2 x y z := by
  dsimp [w1,w2,w3,w4]
  ring
theorem solution (a b c x y z : ℝ) (h : (a^2+a*b+b^2)/3-1 ≤ c) :
    0 ≤ w4 x y z+a*w3 x y z+b*w1 x y z+c*w2 x y z := by
  have hw : 0 ≤ w2 x y z := by
    unfold w2
    nlinarith [sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
  rw [gap]
  let p := -(2*a+b)/3
  let q := -(a+2*b)/3
  let u := x^2-z^2-p*x*y+(p-q)*x*z+q*y*z
  let v := y^2-z^2-q*x*y+(q-p)*y*z+p*x*z
  change 0 ≤ u^2-u*v+v^2+(c-((a^2+a*b+b^2)/3-1))*w2 x y z
  nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg (u-v),mul_nonneg (sub_nonneg.mpr h) hw]
#print axioms gap
#print axioms solution
end LeanMathProofs.Range0251_0300.N0259
