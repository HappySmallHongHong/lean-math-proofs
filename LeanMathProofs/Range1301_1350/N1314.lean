import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1314
/-! UKMT Hamilton2022 question 5. Side-2 square, midpoint of BC, inner circle tangent to AM, CD, DA. Coordinates A=(0,0), B=(2,0), D=(0,2), M=(2,1), center (r,2−r) and signed distance to line 2y−x=0 is r.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2022_Paper.pdf#page=3 -/
theorem radius (r : ℝ) (_hr : 0<r) (h : 2*(2-r)-r=r*Real.sqrt 5) :
    r=3-Real.sqrt 5 := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
  have he : (r-(3-Real.sqrt 5))*(3+Real.sqrt 5)=0 := by nlinarith only [h,hs]
  rcases mul_eq_zero.mp he with he|he <;> linarith
theorem feasible : ∃ r : ℝ, 0<r ∧ r<2 ∧ 2*(2-r)-r=r*Real.sqrt 5 := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
  refine ⟨3-Real.sqrt 5,?_,?_,?_⟩ <;> nlinarith
#print axioms radius
#print axioms feasible
end LeanMathProofs.Range1301_1350.N1314
