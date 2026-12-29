import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1372
/-! UKMT Hamilton2025 Q1. Water tank with base area x and three cylinder cross-sections y>0; initially height h, removing columns reduces heights h−50 and h−80. Same volume v in all stages.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3 -/
theorem classify (x y h v : ℝ) (hy : 0<y)
    (h1 : v=h*(x-3*y)) (h2 : v=(h-50)*(x-2*y))
    (h3 : v=(h-80)*(x-y)) :
    x=6*y ∧ h=200 ∧ v=600*y ∧ h-80-v/x=20 := by
  have hx : x=6*y := by nlinarith only [h1,h2,h3]
  have hh0 : y*(h-200)=0 := by nlinarith only [h1,h2,hx]
  have hh : h=200 := by rcases mul_eq_zero.mp hh0 with h0|h0 <;> linarith
  have hv : v=600*y := by rw [hx,hh] at h1; linarith
  refine ⟨hx,hh,hv,?_⟩
  rw [hx,hh,hv]
  field_simp [ne_of_gt hy]
  ring
#print axioms classify
end LeanMathProofs.Range1351_1400.N1372
