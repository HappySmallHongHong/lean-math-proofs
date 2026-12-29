import Mathlib

/- CMS CLMC2024 Q8. Exactly 18 integers 10–99 have digit sum divisible by five.
   Exact inclusive numeric finite set and decimal quotient/remainder. -/

namespace LeanMathProofs.Range1651_1700.N1656
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem count : ((Finset.Icc 10 99).filter (fun n : ℕ => (n/10+n%10)%5=0)).card=18 := by decide

#print axioms count
end LeanMathProofs.Range1651_1700.N1656
