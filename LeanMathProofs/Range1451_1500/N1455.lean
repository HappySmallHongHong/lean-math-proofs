import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1455
/-! UKMT Junior Mathematical Olympiad 2025 Q2. Four nonzero decimal digits a,b,c,d. a=2c and d=3b; the numeral is divisible by9.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2 -/
def valid (a b c d : ℕ) : Prop :=
  0<a ∧ a<10 ∧ 0<b ∧ b<10 ∧ 0<c ∧ c<10 ∧ 0<d ∧ d<10 ∧
  a=2*c ∧ d=3*b ∧ (1000*a+100*b+10*c+d)%9=0
theorem classify (a b c d : ℕ) : valid a b c d ↔ a=4 ∧ b=3 ∧ c=2 ∧ d=9 := by
  constructor
  · intro h; unfold valid at h; omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩; norm_num [valid]
theorem sanity : valid 4 3 2 9 ∧ ¬valid 2 3 1 9 := by norm_num [valid]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1455
