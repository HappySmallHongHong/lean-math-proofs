import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0828
def Feasible (n : ℕ) : Prop :=
  0<n ∧ ∃ x y : ℝ, x+y=n ∧ x^2+y^2=(n:ℝ)+19

theorem bound {n : ℕ} (h : Feasible n) : n≤7 := by
  obtain ⟨hn,x,y,hs,hq⟩ := h
  have hsq : (n:ℝ)^2≤2*((n:ℝ)+19) := by
    nlinarith [sq_nonneg (x-y),congrArg (fun t : ℝ => t^2) hs]
  by_contra! hn8
  have h8 : (8:ℝ)≤n := by exact_mod_cast hn8
  nlinarith [mul_nonneg (sub_nonneg.mpr h8) (show 0≤(n:ℝ)+6 by positivity)]

theorem attainable : Feasible 7 := by
  refine ⟨by decide,(7+Real.sqrt 3)/2,(7-Real.sqrt 3)/2,by norm_num; ring,?_⟩
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  norm_num
  nlinarith
#print axioms bound
#print axioms attainable
end LeanMathProofs.Range0801_0850.N0828
