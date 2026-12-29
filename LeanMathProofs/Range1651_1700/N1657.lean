import Mathlib

/- CMS CLMC2024 Q9. 3×3 integer grid with all eight lines sum zero, given top-middle −4 and middle-right 2, bottom-left −1.
   Exact eight linear grid constraints. -/

namespace LeanMathProofs.Range1651_1700.N1657
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem grid (a b c d e f g h i : ℤ)
    (hb : b = -4) (hf : f=2)
    (r1 : a+b+c=0) (r2 : d+e+f=0) (r3 : g+h+i=0)
    (c1 : a+d+g=0) (c2 : b+e+h=0) (_c3 : c+f+i=0)
    (d1 : a+e+i=0) (d2 : c+e+g=0) : g= -1 := by omega

#print axioms grid
end LeanMathProofs.Range1651_1700.N1657
