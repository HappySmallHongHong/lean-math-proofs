import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0101_0150.N0120
private theorem quartic (x y z : ℝ) :
    x^4+y^4+z^4 ≥ x*y*z*(x+y+z) := by
  nlinarith [sq_nonneg (x^2-y^2),sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2),
    sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
theorem mr2026_j724 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a^3+b*c)*(b^3+c*a)*(c^3+a*b) ≥ (a*b*c)^2*(a+1)*(b+1)*(c+1) := by
  have h1 := quartic a b c
  have h2 := quartic (a*b) (b*c) (c*a)
  have h3 := mul_nonneg (show 0≤a*b*c by positivity)
    (show 0≤a^4+b^4+c^4-a*b*c*(a+b+c) by linarith)
  nlinarith
#print axioms mr2026_j724
end LeanMathProofs.Range0101_0150.N0120
