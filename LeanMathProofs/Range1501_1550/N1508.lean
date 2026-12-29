import Mathlib

/-! Two-class histogram between-class variance from the cumulative mass and first moment; exact equivalent criterion.
Source: https://web-ext.u-aizu.ac.jp/course/bmclass/documents/otsu1979.pdf#page=2 (Eq9,14,18). -/
namespace LeanMathProofs.Range1501_1550.N1508

noncomputable def between (w m t : ℝ) := w*(m/w-t)^2+(1-w)*((t-m)/(1-w)-t)^2
theorem cumulative_formula (w m t : ℝ) (hw : 0 < w) (hw' : w < 1) :
    between w m t = (t*w-m)^2/(w*(1-w)) := by
  unfold between
  have hw1 : 1-w ≠ 0 := by linarith
  field_simp [ne_of_gt hw,hw1]
  ring
theorem zero_iff_centers (w m t : ℝ) (hw : 0 < w) (hw' : w < 1) :
    between w m t = 0 ↔ m = w*t := by
  rw [cumulative_formula w m t hw hw']
  have h : w*(1-w) ≠ 0 := mul_ne_zero hw.ne' (by linarith)
  constructor
  · intro hz
    rcases div_eq_zero_iff.mp hz with hz | hz
    · have E : t*w-m=0 := pow_eq_zero hz
      nlinarith
    · contradiction
  · intro E
    rw [E]
    ring
#print axioms cumulative_formula
#print axioms zero_iff_centers

end LeanMathProofs.Range1501_1550.N1508
