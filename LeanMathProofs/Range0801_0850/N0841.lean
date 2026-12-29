import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Galois 2019 Q2(c). The perpendicular through the origin has
slope 1/2. The rectangle with axes and first-quadrant vertex (x,y)
has area x*y. -/
namespace LeanMathProofs.Range0801_0850.N0841
theorem answer (x y : ℝ) :
    (0<x ∧ 0<y ∧ (-2)*y = -x ∧ x*y=1352) ↔ x=52 ∧ y=26 := by
  constructor
  · rintro ⟨hx,hy,hl,ha⟩
    have h : (x-52)*(x+52)=0 := by nlinarith
    have hx' := (mul_eq_zero.mp h).resolve_right (by linarith : x+52≠0)
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num
#print axioms answer
end LeanMathProofs.Range0801_0850.N0841
