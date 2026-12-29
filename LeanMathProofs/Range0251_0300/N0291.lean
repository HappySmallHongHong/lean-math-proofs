import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0251_0300.N0291
private theorem ordered (a b c : ℝ) (hab : a≤b)
    (h₁ : a^5+b^3=b^5+c^3) (h₂ : b^5+c^3=c^5+a^3) :
    a=b ∧ b=c := by
  have mono5 : StrictMono (fun x : ℝ => x^5) := (show Odd 5 by decide).strictMono_pow
  have mono3 : StrictMono (fun x : ℝ => x^3) := (show Odd 3 by decide).strictMono_pow
  have hpow : a^5≤b^5 := mono5.monotone hab
  have hcb : c≤b := mono3.le_iff_le.mp (by linarith)
  have hpow2 : c^5≤b^5 := mono5.monotone hcb
  have hca : c≤a := mono3.le_iff_le.mp (by linarith)
  have hpow3 : c^5≤a^5 := mono5.monotone hca
  have hba : b≤a := mono3.le_iff_le.mp (by linarith)
  have he : a=b := le_antisymm hab hba
  have hc : b^3=c^3 := by rw [he] at h₁; linarith
  exact ⟨he,mono3.injective hc⟩
theorem solution (a b c : ℝ) :
    (a^5+b^3=b^5+c^3 ∧ b^5+c^3=c^5+a^3) ↔ a=b ∧ b=c := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases le_total a b with h|h
    · exact ordered a b c h h₁ h₂
    · rcases le_total b c with h'|h'
      · obtain ⟨hbc,hca⟩ := ordered b c a h' h₂ (h₁.trans h₂).symm
        exact ⟨hca.symm.trans hbc.symm,hbc⟩
      · obtain ⟨hca,hab⟩ := ordered c a b (h'.trans h) (h₁.trans h₂).symm h₁
        exact ⟨hab,hab.symm.trans hca.symm⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
end LeanMathProofs.Range0251_0300.N0291
#print axioms LeanMathProofs.Range0251_0300.N0291.solution
