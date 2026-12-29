import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1296
/-! UKMT Cayley2023 question 4. Rectangle inscribed in an isosceles triangle with bases parallel and both upper corners on sloping sides. Normalize triangle width B,height H; rectangle width b,height h; similarity gives b/B=(H−h)/H.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Cayley_2023_Paper.pdf#page=3 -/
theorem area_ratio (B H b h : ℝ) (n : ℕ) (hB : 0<B) (hH : 0<H)
    (hn : 1<n) (hb : B=(n:ℝ)*b) (hs : b*H=B*(H-h)) :
    b*h/(B*H/2)=2/(n:ℝ)-2/(n:ℝ)^2 := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hb' : b=B/(n:ℝ) := (eq_div_iff hn0).2 (by rw [mul_comm]; exact hb.symm)
  have he : H=(H-h)*(n:ℝ) := by
    rw [hb'] at hs
    field_simp [hn0] at hs
    have hz : B*(H-(H-h)*(n:ℝ))=0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hz with hz|hz
    · exact (ne_of_gt hB hz).elim
    · linarith
  have hheight : h=H-H/(n:ℝ) := by
    have he' : H-h=H/(n:ℝ) := (eq_div_iff hn0).2 he.symm
    linarith
  rw [hb',hheight]
  field_simp [ne_of_gt hB,ne_of_gt hH,hn0]
  ring
#print axioms area_ratio
end LeanMathProofs.Range1251_1300.N1296
