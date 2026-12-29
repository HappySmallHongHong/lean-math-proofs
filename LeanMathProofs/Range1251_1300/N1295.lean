import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1295
/-! UKMT Cayley2023 question 1. Four distinct odd decimal digits; their four-digit number divisible by each digit. Whole classification.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Cayley_2023_Paper.pdf#page=3 -/
def number (a b c d : ℕ) : ℕ := 1000*a+100*b+10*c+d
abbrev valid (a b c d : ℕ) : Prop :=
  a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ d%2=1 ∧
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  a ∣ number a b c d ∧ b ∣ number a b c d ∧ c ∣ number a b c d ∧ d ∣ number a b c d
def answers : Finset ℕ := {1395,1935,3195,3915,9135,9315}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem classify_fin :
    ∀ a b c d : Fin 10,
      valid a.val b.val c.val d.val ↔ number a.val b.val c.val d.val ∈ answers := by decide
theorem classify (a b c d : ℕ) (ha : a<10) (hb : b<10) (hc : c<10) (hd : d<10) :
    valid a b c d ↔ number a b c d∈answers :=
  classify_fin ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
#print axioms classify_fin
#print axioms classify
end LeanMathProofs.Range1251_1300.N1295
