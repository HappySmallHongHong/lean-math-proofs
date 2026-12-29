import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0332
noncomputable def bracket (x : ℝ) := max x (1/x)
theorem solution (y : ℝ) (hy : 0<y) :
    5*y*bracket (8*y)*bracket (25*y)=1 ↔ y=1/40 ∨ y=8/125 := by
  have h8 : 0<8*y := by positivity
  have h25 : 0<25*y := by positivity
  have hp1 : 0<y^2 := by positivity
  constructor
  · intro h
    unfold bracket at h
    by_cases h₁ : 8*y≤1/(8*y)
    · rw [max_eq_right h₁] at h
      by_cases h₂ : 25*y≤1/(25*y)
      · rw [max_eq_right h₂] at h
        field_simp at h
        left
        nlinarith
      · rw [max_eq_left (le_of_not_ge h₂)] at h
        field_simp at h
        right
        nlinarith
    · have h₁' : 1/(8*y)≤8*y := le_of_not_ge h₁
      have hsq : 1≤(8*y)*(8*y) := (div_le_iff₀ h8).mp h₁'
      have hy8 : 1/8≤y := by
        by_contra hh
        have hmul := mul_pos (show 0<1-8*y by linarith) (show 0<1+8*y by linarith)
        nlinarith
      have h₂ : 1/(25*y)≤25*y := by
        apply (div_le_iff₀ h25).mpr
        nlinarith [mul_nonneg (show 0≤8*y-1 by linarith) (show 0≤8*y+1 by linarith)]
      rw [max_eq_left h₁',max_eq_left h₂] at h
      have hb := mul_nonneg (show 0≤8*y-1 by linarith) (show 0≤y^2 by positivity)
      have hc := mul_nonneg (show 0≤8*y-1 by linarith) (show 0≤y by linarith)
      nlinarith
  · rintro (rfl|rfl) <;> norm_num [bracket,max_def]
#print axioms solution
end LeanMathProofs.Range0301_0350.N0332
