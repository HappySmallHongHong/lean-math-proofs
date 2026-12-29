import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0121
theorem mr2026_j727 (x y : ℝ) :
    ((y+2*x)^3+(x+2*y)^3-9*(x^3+y^3)=9*(x^2+x*y+y) ∧
     9*(x^2+x*y+y)=18) ↔
    y=1 ∧ (x=(-1+Real.sqrt 5)/2 ∨ x=(-1-Real.sqrt 5)/2) := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h1,h2⟩
    have he : x*y*(x+y)=1 := by nlinarith
    have hq : x*(x+y)=2-y := by nlinarith
    have hh : (2-y)*y=1 := by rw [← hq]; nlinarith
    have hy : y=1 := by
      have hz : (y-1)^2=0 := by nlinarith
      exact sub_eq_zero.mp (pow_eq_zero hz)
    subst y
    have hf : (2*x+1-Real.sqrt 5)*(2*x+1+Real.sqrt 5)=0 := by nlinarith
    refine ⟨rfl,?_⟩
    rcases mul_eq_zero.mp hf with h|h
    · left; linarith
    · right; linarith
  · rintro ⟨rfl,hx|hx⟩ <;> subst x <;> constructor <;> nlinarith [hs, congrArg (fun t : ℝ => t*Real.sqrt 5) hs]
#print axioms mr2026_j727
end LeanMathProofs.Range0101_0150.N0121
