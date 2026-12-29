import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1442
/-! UKMT Junior Mathematical Olympiad 2019 B1. Four distinct decimal digits J,M,O,I, with J,I nonzero, and JMO added three times equals IMO.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3 -/
def valid (j m u i : ℕ) : Prop :=
  0 < j ∧ j < 10 ∧ m < 10 ∧ u < 10 ∧ 0 < i ∧ i < 10 ∧
  j ≠ m ∧ j ≠ u ∧ j ≠ i ∧ m ≠ u ∧ m ≠ i ∧ u ≠ i ∧
  3*(100*j+10*m+u)=100*i+10*m+u
theorem classify (j m u i : ℕ) :
    valid j m u i ↔ (j=1 ∧ m=5 ∧ u=0 ∧ i=4) ∨
       (j=2 ∧ m=5 ∧ u=0 ∧ i=7) := by
  constructor
  · intro h
    unfold valid at h
    omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> norm_num [valid]
theorem sanity : valid 1 5 0 4 ∧ valid 2 5 0 7 ∧ ¬valid 0 5 0 1 := by norm_num [valid]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1442
