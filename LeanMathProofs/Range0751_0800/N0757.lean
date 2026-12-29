import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- S. S. Dragomir, MIA 12 (2009), Theorem 2, Eqs.(3.5),(3.6), p.395,
   https://files.ele-math.com/articles/mia-12-30.pdf#page=5.
   Equivalent compact form valid simultaneously for every real p. -/
namespace LeanMathProofs.Range0751_0800.N0757
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem scalarLower (x y:E) (a b:ℝ) (ha:0≤a) (hb:0≤b) :
    ‖x-y‖*min a b-|a-b| *min ‖x‖ ‖y‖≤‖a • x-b • y‖ ∧
    ‖x-y‖*max a b-|a-b| *max ‖x‖ ‖y‖≤‖a • x-b • y‖ := by
  have e1 : a • (x-y)=(a • x-b • y)+(b-a) • y := by module
  have e2 : b • (x-y)=(a • x-b • y)+(b-a) • x := by module
  have h1 : ‖x-y‖*a-|a-b| *‖y‖≤‖a • x-b • y‖ := by
    have H : ‖a • (x-y)‖≤‖a • x-b • y‖+‖(b-a) • y‖ := e1.symm ▸ norm_add_le _ _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_sub_comm b a] at H
    nlinarith
  have h2 : ‖x-y‖*b-|a-b| *‖x‖≤‖a • x-b • y‖ := by
    have H : ‖b • (x-y)‖≤‖a • x-b • y‖+‖(b-a) • x‖ := e2.symm ▸ norm_add_le _ _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,abs_sub_comm b a] at H
    nlinarith
  constructor
  · rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [min_eq_left h]
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)) _).trans h2
    · rw [min_eq_right h]
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)) _).trans h1
  · rcases le_total a b with h|h
    · rw [max_eq_right h]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)) _).trans h2
    · rw [max_eq_left h]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)) _).trans h1
theorem solution (x y:E) (_hx:x≠0) (_hy:y≠0) (p:ℝ) :
    let a := ‖x‖^(p-1)
    let b := ‖y‖^(p-1)
    ‖x-y‖*min a b-|a-b| *min ‖x‖ ‖y‖≤‖a • x-b • y‖ ∧
    ‖x-y‖*max a b-|a-b| *max ‖x‖ ‖y‖≤‖a • x-b • y‖ :=
  scalarLower x y _ _ (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
#print axioms solution
end LeanMathProofs.Range0751_0800.N0757
