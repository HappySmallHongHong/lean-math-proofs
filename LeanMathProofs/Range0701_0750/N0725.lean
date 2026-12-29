import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! CEMC 2025 Hypatia Q3(c). The two parabola intersections have
abscissae t>u. Their common chord separates the enclosed region into two
pieces, each with area (t-u)^3/6 by the formula supplied by the question. -/
namespace LeanMathProofs.Range0701_0750.N0725
def possible (g h : ℝ) : Prop := ∃ t u : ℝ, u<t ∧
  t^2+(g+h)*t+9= -t^2+g*t+h ∧
  u^2+(g+h)*u+9= -u^2+g*u+h ∧
  (t-u)^3/6+(t-u)^3/6=3087/8
theorem answer (g h : ℝ) : possible g h ↔ h= -27 ∨ h=19 := by
  constructor
  · rintro ⟨t,u,hu,ht,hu',ha⟩
    have hp : (t-u)*(2*(t+u)+h)=0 := by nlinarith
    have hs : h= -2*(t+u) := by rcases mul_eq_zero.mp hp with he|he <;> linarith
    have hprod : 2*t*u=9-h := by
      rw [hs] at ht ⊢
      nlinarith
    have hf : (t-u-21/2)*((t-u)^2+(21/2)*(t-u)+(21/2)^2)=0 := by nlinarith
    have hgap : t-u=21/2 := by
      rcases mul_eq_zero.mp hf with he|he
      · linarith
      · nlinarith
    have hh : (h+27)*(h-19)=0 := by
      nlinarith [congrArg (fun x : ℝ => x^2) hs, congrArg (fun x : ℝ => x^2) hgap]
    rcases mul_eq_zero.mp hh with he|he <;> [left; right] <;> linarith
  · rintro (rfl|rfl)
    · refine ⟨12,3/2,by norm_num,?_⟩
      constructor <;> [ring; constructor <;> ring]
    · refine ⟨1/2,-10,by norm_num,?_⟩
      constructor <;> [ring; constructor <;> ring]
#print axioms answer
end LeanMathProofs.Range0701_0750.N0725
