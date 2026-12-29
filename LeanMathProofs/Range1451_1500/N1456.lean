import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

namespace LeanMathProofs.Range1451_1500.N1456
/-! UKMT Junior Mathematical Olympiad 2025 Q4. Five positive integers a,a+6,a+12,a+18,a+24 all prime.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2 -/
def allPrime (a : ℕ) : Prop :=
  Nat.Prime a ∧ Nat.Prime (a+6) ∧ Nat.Prime (a+12) ∧ Nat.Prime (a+18) ∧ Nat.Prime (a+24)
theorem classify (a : ℕ) : allPrime a ↔ a=5 := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩
    have ha0 : 0<a := h0.pos
    have hf (p : ℕ) (hp : Nat.Prime p) (h : 5∣p) : p=5 :=
      ((Nat.dvd_prime hp).1 h |>.resolve_left (by decide)).symm
    have hr : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
    rcases hr with h|h|h|h|h
    · exact hf a h0 (by omega)
    · have := hf (a+24) h4 (by omega); omega
    · have := hf (a+18) h3 (by omega); omega
    · have := hf (a+12) h2 (by omega); omega
    · have := hf (a+6) h1 (by omega); omega
  · rintro rfl; norm_num [allPrime]
theorem sanity : allPrime 5 ∧ ¬allPrime 7 := by norm_num [allPrime]
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1456
