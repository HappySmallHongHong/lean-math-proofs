import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! Aliyev (2024), p. 3 symmetric parameterized quintic. https://doi.org/10.1186/s13660-024-03107-3 -/
namespace LeanMathProofs.Range0201_0250.N0203
def expr (v a b c : ℝ) :=
  v^2*(a^5+b^5+c^5)-v*(v+2)*(a^4*b+a^4*c+b^4*a+b^4*c+c^4*a+c^4*b)+
  2*v*(a^3*b^2+a^3*c^2+b^3*a^2+b^3*c^2+c^3*a^2+c^3*b^2)+
  (v+2)^2*a*b*c*(a^2+b^2+c^2)-4*(v+1)*a*b*c*(a*b+b*c+c*a)
theorem gap (v a b c : ℝ) :
    let x := (b+c-a)/2
    let y := (c+a-b)/2
    let z := (a+b-c)/2
    expr v a b c = 4*(x*(y-z)^2*(v*x-y-z)^2+
      y*(x-z)^2*(v*y-x-z)^2+z*(y-x)^2*(v*z-y-x)^2) := by
  dsimp [expr]
  ring
theorem solution (v a b c : ℝ) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c)
    (h1 : a < b+c) (h2 : b < c+a) (h3 : c < a+b) : 0 ≤ expr v a b c := by
  rw [gap]
  have : 0 ≤ (b+c-a)/2 := by linarith
  have : 0 ≤ (c+a-b)/2 := by linarith
  have : 0 ≤ (a+b-c)/2 := by linarith
  positivity
#print axioms gap
#print axioms solution
end LeanMathProofs.Range0201_0250.N0203
