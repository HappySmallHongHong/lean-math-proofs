import Mathlib

/- CMS CLMC2026 C2. Last two digits of 2^2026 + 0^2026 + 2^2026 + 6^2026 equal 84.
   Natural remainder modulo 100; kernel arithmetic. -/

namespace LeanMathProofs.Range1601_1650.N1648
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem answer : ((2:ℕ)^2026+0^2026+2^2026+6^2026)%100=84 := by norm_num

#print axioms answer
end LeanMathProofs.Range1601_1650.N1648
