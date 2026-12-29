import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC 2012 Galois Q3(c). Positive x/y intercepts p,q on the line
through (2,6), with slope m and triangle area 25. -/
namespace LeanMathProofs.Range1001_1050.N1010

def Valid (m : ℝ) : Prop :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ 6 = 2*m+q ∧ 0 = m*p+q ∧ p*q=50

theorem slopes (m : ℝ) : Valid m ↔ m = -2 ∨ m = -(9/2) := by
  constructor
  · rintro ⟨p,q,hp,hq,hline,hint,harea⟩
    have h₁ : m*p = -q := by linarith
    have h₂ : m*(p*q) = -q^2 := by rw [← mul_assoc,h₁]; ring
    rw [harea] at h₂
    have h₃ : q = 6-2*m := by linarith
    rw [h₃] at h₂
    have hf : (m+2)*(2*m+9)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h <;> [left; right] <;> linarith
  · rintro (rfl|rfl)
    · exact ⟨5,10,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨10/3,15,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms slopes
end LeanMathProofs.Range1001_1050.N1010
