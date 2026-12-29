import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0567
/-- The min-max equation has precisely the bounded pairs with second coordinate at least 60. -/
theorem criterion (x y : ℕ) :
    max 60 (min x y) = min (max 60 x) y ↔ 60 ≤ y := by
  constructor
  · intro h
    have h1 : 60 ≤ max 60 (min x y) := le_max_left _ _
    have h2 : min (max 60 x) y ≤ y := min_le_right _ _
    omega
  · intro hy
    omega
def pairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 100).product (Finset.Icc 1 100)).filter
     (fun p => max 60 (min p.1 p.2) = min (max 60 p.1) p.2)
theorem solution : pairs.card = 4100 := by
  have h : pairs = (Finset.Icc 1 100).product (Finset.Icc 60 100) := by
    ext p
    simp [pairs, criterion]
    omega
  rw [h]
  change ((Finset.Icc 1 100 : Finset ℕ) ×ˢ (Finset.Icc 60 100 : Finset ℕ)).card = 4100
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
#print axioms solution
end LeanMathProofs.Range0551_0600.N0567
