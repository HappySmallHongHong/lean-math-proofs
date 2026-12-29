import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
/-!
# CIMC 2018 A5
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018CIMC.html
P=(1,1), Q=(4,5), R=(a,b), 0≤a,b≤10 integral. The triangle's
doubled area is the absolute determinant |3(b−1)−4(a−1)|, so the
target area 6 is equivalent to the integer determinant magnitude 12.
The five possible coordinate pairs are listed by iff.
-/
namespace LeanMathProofs.Range0351_0400.N0400
def Config (a b : ℤ) : Prop :=
  0≤a ∧ a≤10 ∧ 0≤b ∧ b≤10 ∧ |3*(b-1)-4*(a-1)|=12
theorem coordinates_iff (a b : ℤ) :
    Config a b ↔ (a,b)=(1,5) ∨ (a,b)=(4,1) ∨ (a,b)=(4,9) ∨
    (a,b)=(7,5) ∨ (a,b)=(10,9) := by
  constructor
  · rintro ⟨ha,ha',hb,hb',h⟩
    simp only [Prod.mk.injEq]
    by_cases hp : 0≤3*(b-1)-4*(a-1)
    · rw [abs_of_nonneg hp] at h
      omega
    · rw [abs_of_neg (lt_of_not_ge hp)] at h
      omega
  · rintro (h|h|h|h|h) <;> simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl,rfl⟩ <;> unfold Config <;> decide
#print axioms coordinates_iff
end LeanMathProofs.Range0351_0400.N0400
