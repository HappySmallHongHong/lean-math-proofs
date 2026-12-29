import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1458
/-! UKMT Junior Mathematical Olympiad 2026 Q1. Displayed word-sum YUMS+YUM=2026, all four letters decimal digits (source does not require distinctness).
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2 -/
def valid (y u m s : ℕ) : Prop :=
  y<10 ∧ u<10 ∧ m<10 ∧ s<10 ∧ 1100*y+110*u+11*m+s=2026
theorem classify (y u m s : ℕ) : valid y u m s ↔ y=1 ∧ u=8 ∧ m=4 ∧ s=2 := by
  constructor
  · intro h; unfold valid at h; omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩; norm_num [valid]
theorem sanity : valid 1 8 4 2 ∧ ¬valid 0 8 4 2 := by norm_num [valid]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1458
