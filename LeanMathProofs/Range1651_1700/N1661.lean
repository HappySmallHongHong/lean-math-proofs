import Mathlib

/- CMS CJMC2025 C4. Exactly 52 three-digit integers contain a digit equal to product of the other two.
   Exact inclusive 100–999 filter; all three possible product positions. -/

namespace LeanMathProofs.Range1651_1700.N1661
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def qualifies (n : ℕ) : Prop :=
  let a := n/100; let b := n/10%10; let c := n%10
  a*b=c ∨ a*c=b ∨ b*c=a
instance (n : ℕ) : Decidable (qualifies n) := by unfold qualifies; infer_instance
theorem count : ((Finset.Icc 100 999).filter qualifies).card=52 := by decide

#print axioms count
end LeanMathProofs.Range1651_1700.N1661
