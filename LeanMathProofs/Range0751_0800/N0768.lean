import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0768
theorem solution (a b : ℝ) :
   (∃ g : ℝ→ℝ, (∀ x, a*g x+b=x) ∧ (∀ x, g (a*x+b)=x) ∧
      (∀ x, a*x+b-g x=44)) ↔ a=1 ∧ b=22 := by
  constructor
  · rintro ⟨g,hfg,_hgf,hd⟩
    have hg : ∀ x, g x=a*x+b-44 := by intro x; linarith [hd x]
    have h0 := hfg 0
    have h1 := hfg 1
    rw [hg] at h0 h1
    have hfac : (a-1)*(a+1)=0 := by nlinarith only [h0,h1]
    rcases mul_eq_zero.mp hfac with hh|hh
    · have ha : a=1 := by linarith
      subst a
      exact ⟨rfl,by linarith⟩
    · have ha : a= -1 := by linarith
      rw [ha] at h0
      linarith
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun x => x-22,by intro x; ring,by intro x; ring,by intro x; ring⟩
#print axioms solution
end LeanMathProofs.Range0751_0800.N0768
