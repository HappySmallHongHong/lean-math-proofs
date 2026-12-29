import Mathlib.Tactic

namespace LeanMathProofs.Corrections.C0014

theorem corrected_case (x : ℤ) :
    x^2-x+1=3 ↔ x = -1 ∨ x = 2 := by
  constructor
  · intro h
    have hf : (x+1)*(x-2)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hz|hz
    · left; omega
    · right; omega
  · rintro (rfl|rfl) <;> norm_num

theorem source_counterexample :
    (2:ℤ)^2-2+1=3 ∧ (2:ℤ) ≠ -1 ∧ (2:ℤ) ≠ 3 ∧
      (3:ℤ)^2-3+1 ≠ 3 := by norm_num

theorem six_not_power_three (n : ℕ) : (3:ℕ)^n≠6 := by
  intro h
  rcases n with _|n
  · norm_num at h
  rcases n with _|n
  · norm_num at h
  have h9 : 9 ∣ (3:ℕ)^(n+1+1) :=
    ⟨3^n, by rw [pow_succ,pow_succ]; ring⟩
  rw [h] at h9
  norm_num at h9

#print axioms corrected_case
#print axioms source_counterexample
#print axioms six_not_power_three
end LeanMathProofs.Corrections.C0014
