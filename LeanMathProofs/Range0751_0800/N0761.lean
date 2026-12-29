import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0761
theorem solution (a b c : ℝ) :
    (a+b+c=60 ∧ b-a=c-b ∧ ∃ q : ℝ, b=(a-2)*q ∧ c+3=b*q) ↔
      (a=18 ∧ b=20 ∧ c=22) ∨ (a=27 ∧ b=20 ∧ c=13) := by
  constructor
  · rintro ⟨hs,ha,q,h1,h2⟩
    have hb : b=20 := by linarith
    have hc : c=40-a := by linarith
    have hprod : b^2=(a-2)*(c+3) := by rw [h2,←mul_assoc, mul_comm (a-2) b,mul_assoc,←h1]; ring
    rw [hb,hc] at hprod
    have hh : (a-18)*(a-27)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · left; exact ⟨by linarith,hb,by linarith⟩
    · right; exact ⟨by linarith,hb,by linarith⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨by norm_num,by norm_num,5/4,by norm_num,by norm_num⟩
    · exact ⟨by norm_num,by norm_num,4/5,by norm_num,by norm_num⟩
#print axioms solution
end LeanMathProofs.Range0751_0800.N0761
