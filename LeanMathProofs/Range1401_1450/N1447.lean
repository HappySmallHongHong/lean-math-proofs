import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1447
/-! UKMT Junior Mathematical Olympiad 2021 B5. Positive integer Fibonacci-type sequence with first two terms a,b; eighth term 400.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3 -/
def seq (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => seq a b n+seq a b (n+1)
theorem eighth (a b : ℕ) : seq a b 7=8*a+13*b := by simp [seq]; omega
theorem classify (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    seq a b 7=400 ↔ (a=11 ∧ b=24) ∨ (a=24 ∧ b=16) ∨ (a=37 ∧ b=8) := by
  rw [eighth]; omega
theorem minimum (a b : ℕ) (ha : 0<a) (hb : 0<b) (h : seq a b 7=400) :
    35≤seq a b 2 := by
  have hh := (classify a b ha hb).1 h
  simp [seq]; omega
theorem attained : seq 11 24 7=400 ∧ seq 11 24 2=35 := by decide
#print axioms eighth
#print axioms classify
#print axioms minimum
#print axioms attained
end LeanMathProofs.Range1401_1450.N1447
