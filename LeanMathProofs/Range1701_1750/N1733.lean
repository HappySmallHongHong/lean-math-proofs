import Mathlib
namespace LeanMathProofs.Range1701_1750.N1733
/- Kushwah and Dumka, JCMCC130 (2026), Lemma4.1 p116. Nonzero zero-divisor bipartition in the unit graph of Z/(pq). -/
def unitPair (p q x y : ℕ) : Prop := ¬ p ∣ x+y ∧ ¬ q ∣ x+y
theorem same_class_left (p q a b : ℕ) : ¬unitPair p q (a*p) (b*p) := by
  intro h
  exact h.1 ⟨a+b,by ring⟩
theorem same_class_right (p q a b : ℕ) : ¬unitPair p q (a*q) (b*q) := by
  intro h
  exact h.2 ⟨a+b,by ring⟩
theorem cross (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (ha : 0<a) (ha' : a<q) (hb : 0<b) (hb' : b<p) :
    unitPair p q (a*p) (b*q) := by
  have hpq : ¬p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h|h
    · exact hp.ne_one h
    · exact hne h
  have hqp : ¬q ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h
    · exact hq.ne_one h
    · exact hne h.symm
  constructor
  · intro h
    have hd : p ∣ b*q := by
      simpa using Nat.dvd_sub h (show p ∣ a*p from dvd_mul_left p a)
    rcases hp.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd hb h; omega
    · exact hpq h
  · intro h
    have hd : q ∣ a*p := by
      have h' : q ∣ b*q+a*p := by simpa [add_comm] using h
      simpa using Nat.dvd_sub h' (show q ∣ b*q from dvd_mul_left q b)
    rcases hq.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd ha h; omega
    · exact hqp h
theorem nontrivial : unitPair 3 5 6 10 ∧ ¬unitPair 3 5 3 6 := by unfold unitPair; decide
#print axioms same_class_left
#print axioms same_class_right
#print axioms cross
#print axioms nontrivial
end LeanMathProofs.Range1701_1750.N1733
