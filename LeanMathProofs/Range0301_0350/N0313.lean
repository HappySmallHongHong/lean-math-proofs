import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Radulescu et al. (2012), Lemma 2.4. https://files.ele-math.com/articles/mia-15-16.pdf#page=3 -/
namespace LeanMathProofs.Range0301_0350.N0313
theorem solution (x y : ℝ) (hy : 1≤y) (hxy : y≤x) :
    0≤x*(x^3-y^3)+y*(y^3+1)-2*x^3+2 := by
  let u := x-y
  let v := y-1
  have hu : 0≤u := sub_nonneg.mpr hxy
  have hv : 0≤v := sub_nonneg.mpr hy
  have he : x*(x^3-y^3)+y*(y^3+1)-2*x^3+2 =
    (u-3/5)^2*(u^2+16*u/5+87/25)+3*u/125+618/2500+
    v^4+(v-1/2)^2*(2*v+2)+v/8+
    6*v*(u-1/4)^2+4*u^3*v+6*u^2*v^2+3*u*v^3+3*u*v^2 := by dsimp [u,v]; ring
  rw [he]
  positivity
#print axioms solution
end LeanMathProofs.Range0301_0350.N0313
