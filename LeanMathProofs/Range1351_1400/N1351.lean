import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1351
/-! UKMT Cayley2025 Q3. Rectangular block sides 7,8,x with x>8. Cylindrical tank base area a; same water volume v at heights 7,6,5 after rotating block. Water remains below or equal block top in each configuration.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3 -/
theorem classify (x a v : ℝ) (_hx : 8<x)
    (h1 : v=7*(a-8*x)) (h2 : v=6*(a-7*x)) (h3 : v=5*(a-56)) :
    x=10 ∧ a=140 ∧ v=420 ∧ 5-v/a=2 := by
  have hx : x=10 := by linarith
  have ha : a=140 := by linarith
  have hv : v=420 := by linarith
  norm_num [hx,ha,hv]
#print axioms classify
end LeanMathProofs.Range1351_1400.N1351
