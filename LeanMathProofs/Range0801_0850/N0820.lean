import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0820
abbrev Dig := Fin 10
def admissible (p : Dig × Dig) : Prop :=
  0<p.1.val ∧ ∃ k : Fin 10, 0<k.val ∧
    (10*(p.1.val:ℤ)+p.2.val)-(10*(p.2.val:ℤ)+p.1.val)=(k.val:ℤ)^2
instance (p : Dig×Dig) : Decidable (admissible p) := by unfold admissible; infer_instance
theorem count : (Finset.univ.filter admissible).card=16 := by decide +kernel
theorem exact_predicate (p : Dig×Dig) : admissible p ↔
    0<p.1.val ∧ ∃ k : ℕ, 0<k ∧
      (10*(p.1.val:ℤ)+p.2.val)-(10*(p.2.val:ℤ)+p.1.val)=(k:ℤ)^2 := by
  constructor
  · rintro ⟨h,k,hk,he⟩
    exact ⟨h,k.val,hk,he⟩
  · rintro ⟨h,k,hk,he⟩
    have hp := p.1.isLt
    have hq := p.2.isLt
    have hklt : k<10 := by
      by_contra! hn
      have hn' : 10≤(k:ℤ) := by omega
      nlinarith
    exact ⟨h,⟨k,hklt⟩,hk,he⟩
#print axioms count
#print axioms exact_predicate
end LeanMathProofs.Range0801_0850.N0820
