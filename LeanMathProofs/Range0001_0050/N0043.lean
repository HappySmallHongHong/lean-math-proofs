import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace LeanMathProofs.Range0001_0050.N0043
-- A four-digit number split into its two-digit prefix and two-digit suffix.
theorem solution (a b : ℕ) (ha : 10 ≤ a) (ha' : a < 100) (hb : b < 100) :
    (a+b)^2 = 100*a+b ↔ (a=20 ∧ b=25) ∨ (a=30 ∧ b=25) ∨ (a=98 ∧ b=1) := by
  constructor
  · intro h
    let n := a+b
    have hn : n = a+b := rfl
    have hs : n^2 = 100*a+b := by rw [hn,h]
    have hlow : 32 ≤ n := by
      by_contra hbad
      have hle : n ≤ 31 := by omega
      have hsq := Nat.pow_le_pow_left hle 2
      omega
    have hhigh : n < 100 := by
      by_contra hbad
      have hle : 100 ≤ n := by omega
      have hsq := Nat.pow_le_pow_left hle 2
      omega
    interval_cases n <;> norm_num at hs <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
end LeanMathProofs.Range0001_0050.N0043
#print axioms LeanMathProofs.Range0001_0050.N0043.solution
