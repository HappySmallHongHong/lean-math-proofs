import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1454
/-! UKMT Junior Mathematical Olympiad 2025 Q1. Large outer square side a+b, two white squares sides a>b>0 integer. Shaded complementary rectangles have total area 286.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2 -/
theorem classify (a b : ℕ) (hb : 0<b) (hab : b<a) :
    2*a*b=286 ↔ (a=143 ∧ b=1) ∨ (a=13 ∧ b=11) := by
  constructor
  · intro h
    have h1 : a*b=143 := by rw [Nat.mul_assoc] at h; omega
    have h2 : b*b≤a*b := Nat.mul_le_mul_right b hab.le
    have h3 : b≤11 := by
      by_contra! he
      have hh := Nat.mul_le_mul (show 12≤b by omega) (show 12≤b by omega)
      omega
    interval_cases b <;> simp_all <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
theorem sanity : 2*143*1=286 ∧ 2*13*11=286 ∧ 2*14*11≠286 := by decide
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1454
