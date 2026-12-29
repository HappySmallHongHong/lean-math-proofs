import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- S. S. Dragomir, MIA 12 (2009), Theorem 1, Eqs.(2.7),(2.8), p.393,
   https://files.ele-math.com/articles/mia-12-30.pdf#page=3.
   Equivalent compact form, valid simultaneously for every real p:
   min/max of powered norms encode all three printed parameter cases. -/
namespace LeanMathProofs.Range0751_0800.N0758
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem scalarUpper (x y:E) (a b:ℝ) (ha:0≤a) (hb:0≤b) :
    ‖a • x-b • y‖ ≤ ‖x-y‖*max a b+|a-b| *min ‖x‖ ‖y‖ ∧
    ‖a • x-b • y‖ ≤ ‖x-y‖*min a b+|a-b| *max ‖x‖ ‖y‖ := by
  have e1 : a • x-b • y=a • (x-y)+(a-b) • y := by module
  have e2 : a • x-b • y=b • (x-y)+(a-b) • x := by module
  have h1 : ‖a • x-b • y‖≤‖x-y‖*a+|a-b| *‖y‖ := by
    rw [e1]
    calc
      _ ≤ ‖a • (x-y)‖+‖(a-b) • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]; ring
  have h2 : ‖a • x-b • y‖≤‖x-y‖*b+|a-b| *‖x‖ := by
    rw [e2]
    calc
      _ ≤ ‖b • (x-y)‖+‖(a-b) • x‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb]; ring
  constructor
  · rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [min_eq_left h]
      exact h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) _)
    · rw [min_eq_right h]
      exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) _)
  · rcases le_total a b with h|h
    · rw [min_eq_left h]
      exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)) _)
    · rw [min_eq_right h]
      exact h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)) _)
theorem solution (x y:E) (_hx:x≠0) (_hy:y≠0) (p:ℝ) :
    let a := ‖x‖^(p-1)
    let b := ‖y‖^(p-1)
    ‖a • x-b • y‖≤‖x-y‖*max a b+|a-b| *min ‖x‖ ‖y‖ ∧
    ‖a • x-b • y‖≤‖x-y‖*min a b+|a-b| *max ‖x‖ ‖y‖ :=
  scalarUpper x y _ _ (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
#print axioms solution
end LeanMathProofs.Range0751_0800.N0758
