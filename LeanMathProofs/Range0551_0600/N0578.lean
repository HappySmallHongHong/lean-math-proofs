import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0578
open scoped BigOperators

def grids : Finset (ℕ×ℕ) := {(1,112),(2,67),(4,37),(7,22),(12,13)}

theorem classification (a b : ℕ) :
    (a,b) ∈ grids ↔ 0<a ∧ a<b ∧ 2*a*b+a+b=337 := by
  constructor
  · intro h
    simp [grids] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rintro ⟨ha,hab,he⟩
    have hbound : a≤12 := by
      by_contra! hn
      have hB : 14≤b := by omega
      have hAB : 182≤a*b := Nat.mul_le_mul (show 13≤a by omega) hB
      rw [Nat.mul_assoc] at he
      omega
    simp [grids]
    interval_cases a <;> omega

theorem total_area : ∑ p ∈ grids, p.1*p.2=704 := by decide +kernel

#print axioms classification
#print axioms total_area
end LeanMathProofs.Range0551_0600.N0578
