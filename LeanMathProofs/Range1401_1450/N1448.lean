import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1448
/-! UKMT Junior Mathematical Olympiad 2022 B2. Two-digit interior angles ab,ac,cd,bd read from a 2×2 digit grid, sum 360 degrees; a,b,c nonzero digit, d digit.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2022_Paper-1.pdf#page=3 -/
def valid (a b c d : ℕ) : Prop :=
    0<a ∧ a<10 ∧ 0<b ∧ b<10 ∧ 0<c ∧ c<10 ∧ d<10 ∧
    (10*a+b)+(10*a+c)+(10*c+d)+(10*b+d)=360
theorem classify (a b c d : ℕ) :
    valid a b c d ↔
    (a=8 ∧ b=9 ∧ c=9 ∧ d=1) ∨
    (a=9 ∧ b=7 ∧ c=9 ∧ d=2) ∨
    (a=9 ∧ b=8 ∧ c=8 ∧ d=2) ∨
    (a=9 ∧ b=9 ∧ c=7 ∧ d=2) := by
  constructor
  · intro h; unfold valid at h
    obtain ⟨ha,ha',hb,hb',hc,hc',hd,he⟩ := h
    have ha8 : 8 ≤ a := by omega
    interval_cases a <;> interval_cases d <;> omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> norm_num [valid]
theorem sanity : valid 8 9 9 1 ∧ valid 9 8 8 2 ∧ ¬valid 7 9 9 1 := by norm_num [valid]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1448
