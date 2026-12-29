import Mathlib

/- CMS CLMC2024 Q12. Twelve increasing positive Fibonacci-type terms, seventh=184 imply twelfth=2042.
   Zero-based recursive sequence with first two positive increasing terms; recurrence enforces later positivity/growth. -/

namespace LeanMathProofs.Range1651_1700.N1659
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def seq (x y : ℕ) : ℕ → ℕ
| 0 => x
| 1 => y
| n+2 => seq x y n + seq x y (n+1)
theorem answer (x y : ℕ) (hx : 0<x) (hxy : x<y) (h : seq x y 6=184) : seq x y 11=2042 := by
  simp [seq] at h ⊢
  omega

#print axioms answer
end LeanMathProofs.Range1651_1700.N1659
