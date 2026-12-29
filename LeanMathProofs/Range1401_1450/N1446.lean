import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1446
/-! UKMT Junior Mathematical Olympiad 2021 B4. Different nonzero digits A,B,C satisfy ABC+BCA+CAB=ABBC.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3 -/
def valid (a b c : ℕ) : Prop :=
    0<a ∧ a<10 ∧ 0<b ∧ b<10 ∧ 0<c ∧ c<10 ∧
    a≠b ∧ b≠c ∧ a≠c ∧ 111*(a+b+c)=1000*a+110*b+c
theorem classify (a b c : ℕ) : valid a b c ↔ a=1 ∧ b=9 ∧ c=8 := by
  constructor
  · intro h
    unfold valid at h
    obtain ⟨ha,ha',hb,hb',hc,hc',_,_,_,he⟩ := h
    interval_cases a <;> interval_cases c <;> omega
  · rintro ⟨rfl,rfl,rfl⟩; norm_num [valid]
theorem sanity : valid 1 9 8 ∧ ¬valid 1 8 9 := by norm_num [valid]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1446
