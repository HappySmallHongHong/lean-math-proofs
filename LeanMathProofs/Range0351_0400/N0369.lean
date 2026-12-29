import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- N. Minculete, MIA 22 (2019) pp.1137–1144, Theorems 1 and 2
(and combined Eq.2.7, p.1140), https://doi.org/10.7153/mia-2019-22-78.
A two-sided estimate of the Cauchy–Schwarz defect by norm defects. -/
namespace LeanMathProofs.Range0351_0400.N0369
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ordered (x y : E) (_h : ‖y‖ ≤ ‖x‖) :
    ‖x‖ * (‖x‖ + ‖y‖ - ‖x+y‖) ≤ ‖x‖ * ‖y‖ - inner (𝕜:=ℝ) x y ∧
    ‖x‖ * (‖x-y‖ - (‖x‖-‖y‖)) ≥ ‖x‖ * ‖y‖ - inner (𝕜:=ℝ) x y := by
  have h1 := real_inner_le_norm x (x+y)
  have h2 := real_inner_le_norm x (x-y)
  simp [inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq] at h1 h2
  constructor <;> nlinarith

theorem solution (x y : E) :
    max ‖x‖ ‖y‖ * (‖x‖+‖y‖-‖x+y‖) ≤ ‖x‖*‖y‖-inner (𝕜:=ℝ) x y ∧
    ‖x‖*‖y‖-inner (𝕜:=ℝ) x y ≤ max ‖x‖ ‖y‖ * (‖x-y‖-|‖x‖-‖y‖|) := by
  rcases le_total ‖y‖ ‖x‖ with h|h
  · simpa [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] using ordered x y h
  · have H := ordered y x h
    rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · simpa only [max_eq_right h,add_comm,real_inner_comm y x,mul_comm ‖y‖ ‖x‖] using H.1
    · simpa only [norm_sub_rev y x,real_inner_comm y x,mul_comm ‖y‖ ‖x‖,neg_sub] using H.2
#print axioms solution
end LeanMathProofs.Range0351_0400.N0369
