import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1373
/-! UKMT Hamilton2025 Q3. Parallelogram ABCD, X on BC. Given angle equality identifies ABX and ADC as similar, with AX:AC=5:7. Model uses resulting side equations for scale factor 5/7, opposite sides equal and BC=BX+XC.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3 -/
theorem ratio (ab ad bx cx : ℝ) (hbx : 0<bx)
    (h1 : 5*ad=7*ab) (h2 : 5*ab=7*bx) (h3 : ad=bx+cx) :
    cx/bx=24/25 := by
  apply (div_eq_iff (ne_of_gt hbx)).2
  linarith
#print axioms ratio
end LeanMathProofs.Range1351_1400.N1373
