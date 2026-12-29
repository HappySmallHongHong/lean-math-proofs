import Mathlib.Tactic

/- Heliyon 2018 e00863, Example 2 Eq. (7), pp.3–4:
division satisfies the right absorbing constant law at 0, not at 1. -/
namespace LeanMathProofs.Corrections.C0038
noncomputable section

def op (x y : ℝ) : ℝ := if x ≠ 0 ∧ y ≠ 0 then y / x else 0

def PSRU (e : ℝ) : Prop :=
  (∀ x, op x e = e) ∧ (∀ x y z, op x (op y z) = op y (op x z))

theorem op_eq_div (x y : ℝ) : op x y = y / x := by
  by_cases hx : x = 0
  · simp [op,hx]
  by_cases hy : y = 0
  · simp [op,hy]
  · simp [op,hx,hy]

theorem printed_one_fails : op 2 1 = (1:ℝ)/2 ∧ ¬ PSRU 1 := by
  constructor
  · norm_num [op_eq_div]
  · intro h
    have H := h.1 2
    norm_num [op_eq_div] at H

theorem repaired_zero : PSRU 0 := by
  constructor
  · intro x
    simp [op_eq_div]
  · intro x y z
    simp only [op_eq_div, div_eq_mul_inv]
    ring

theorem zero_is_only_constant (e : ℝ) : PSRU e ↔ e=0 := by
  constructor
  · intro h
    have h0 := h.1 0
    simpa [op_eq_div] using h0.symm
  · rintro rfl
    exact repaired_zero

theorem repaired_not_BE : op 2 2 ≠ (0:ℝ) := by norm_num [op_eq_div]

#print axioms op_eq_div
#print axioms printed_one_fails
#print axioms repaired_zero
#print axioms zero_is_only_constant
#print axioms repaired_not_BE
end
end LeanMathProofs.Corrections.C0038
