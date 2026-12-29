import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1349
/-! UKMT Cayley2024 Q3. Positive integer n<2024 divisible by 39 times its decimal digit sum.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Mathematical-Olympiad-2024-Question-Paper-1-1.pdf#page=3 -/
def digitSum (n : ℕ) : ℕ := n%10 + n/10%10 + n/100%10 + n/1000%10
set_option maxRecDepth 10000 in
theorem finite_classification :
    ∀ k : Fin 52, 0<k.val →
      (39*digitSum (39*k.val) ∣ 39*k.val ↔ k.val=9 ∨ k.val=18 ∨ k.val=27 ∨ k.val=36) := by decide
theorem classify (n : ℕ) (hn : 0<n) (hb : n<2024) :
    39*digitSum n ∣ n ↔ n=351 ∨ n=702 ∨ n=1053 ∨ n=1404 := by
  constructor
  · intro h
    have hd : 39 ∣ n := dvd_trans (dvd_mul_right 39 _) h
    obtain ⟨k,rfl⟩ := hd
    have hk : k<52 := by omega
    have hk0 : 0<k := by omega
    have hc := (finite_classification ⟨k,hk⟩ hk0).1 h
    change k=9 ∨ k=18 ∨ k=27 ∨ k=36 at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  · rintro (rfl|rfl|rfl|rfl) <;> decide
#print axioms finite_classification
#print axioms classify
end LeanMathProofs.Range1301_1350.N1349
