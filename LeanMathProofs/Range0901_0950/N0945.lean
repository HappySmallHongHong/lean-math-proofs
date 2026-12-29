import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC Galois 2014 Q4(b). A third circle of radius r is internally positioned
between points of tangency of circles of radii 4,9 along a line. x and y
are the positive horizontal distances to its tangency point. -/
namespace LeanMathProofs.Range0901_0950.N0945
theorem answer (r x y : ℝ) ( _hr : 0<r) (hx : 0<x) (_hy : 0<y)
    (hxy : x+y=24) (h1 : x^2+(r-4)^2=(r+4)^2)
    (h2 : y^2+(r-9)^2=(r+9)^2) :
    r=144/25 ∧ x=48/5 ∧ y=72/5 := by
  have h3 : x^2=16*r := by nlinarith
  have h4 : y^2=36*r := by nlinarith
  have hf : (3*x-2*y)*(3*x+2*y)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h|h
  · have xx : x=48/5 := by linarith
    have yy : y=72/5 := by linarith
    exact ⟨by rw [xx] at h3; linarith,xx,yy⟩
  · linarith
theorem feasible : ∃ r x y : ℝ, 0<r ∧ 0<x ∧ 0<y ∧ x+y=24 ∧
    x^2+(r-4)^2=(r+4)^2 ∧ y^2+(r-9)^2=(r+9)^2 := by
  refine ⟨144/25,48/5,72/5,?_⟩
  norm_num
#print axioms answer
#print axioms feasible
end LeanMathProofs.Range0901_0950.N0945
