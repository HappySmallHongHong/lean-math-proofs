import Mathlib.Tactic


namespace LeanMathProofs.Range1401_1450.N1449
/-! UKMT Junior Mathematical Olympiad 2023 B5. Decimal eleven-digit number A123456789B with A 1..9, B 0..9. Exactly eight divisibility tests by integers 1..9 succeed.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Paper-2.pdf#page=3 -/
def number (a b : ℕ) := 10000000000*a+1234567890+b
def countDiv (x : ℕ) : ℕ :=
    ((Finset.Icc 1 9).filter (fun k => x%k=0)).card
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem finite_classify :
    ∀ a b : Fin 10, 0<a.val → (countDiv (number a.val b.val)=8 ↔ a.val=3 ∧ b.val=6) := by decide
theorem classify (a b : ℕ) (ha : 0<a) (ha' : a<10) (hb : b<10) :
    countDiv (number a b)=8 ↔ a=3 ∧ b=6 :=
  finite_classify ⟨a,ha'⟩ ⟨b,hb⟩ ha
theorem sanity : countDiv 31234567896=8 ∧ countDiv 31234567895≠8 := by decide
#print axioms finite_classify
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1449
