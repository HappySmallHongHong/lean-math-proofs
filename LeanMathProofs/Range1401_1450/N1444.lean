import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1444
/-! UKMT Junior Mathematical Olympiad 2019 B5. Digital 24-hour display HH:MM; hours 0..23 and minutes 0..59, leading zeroes allowed.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3 -/
def containsFive (h m : ℕ) : Bool :=
  (h/10==5) || (h%10==5) || (m/10==5) || (m%10==5)
def displays : Finset (Fin 24 × Fin 60) :=
  Finset.univ.filter (fun p => containsFive p.1.val p.2.val)
theorem membership (h : Fin 24) (m : Fin 60) :
    (h,m)∈displays ↔ h.val/10=5 ∨ h.val%10=5 ∨ m.val/10=5 ∨ m.val%10=5 := by
  simp [displays,containsFive,Bool.or_eq_true,or_assoc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem count : displays.card=450 := by decide
set_option maxRecDepth 100000 in
theorem sanity : (5,0)∈displays ∧ (23,55)∈displays ∧ (4,44)∉displays := by decide
#print axioms membership
#print axioms count
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1444
