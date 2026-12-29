import Mathlib

/-! Optimal regularized second-order tree leaf weight, exact excess objective and uniqueness for positive curvature.
Source: https://arxiv.org/pdf/1603.02754#page=3 (Chen–Guestrin Eq5–6). -/
namespace LeanMathProofs.Range1501_1550.N1521

noncomputable def objective (G H lambda w : ℝ) := G*w+(H+lambda)*w^2/2
theorem exact_excess (G H lambda w : ℝ) (h : 0 < H+lambda) :
  objective G H lambda w - objective G H lambda (-G/(H+lambda)) =
     (H+lambda)/2*(w+G/(H+lambda))^2 := by
  unfold objective
  field_simp
  ring
theorem unique_min (G H lambda w : ℝ) (h : 0 < H+lambda) :
    objective G H lambda (-G/(H+lambda)) ≤ objective G H lambda w ∧
      (objective G H lambda (-G/(H+lambda)) = objective G H lambda w ↔ w = -G/(H+lambda)) := by
  have E := exact_excess G H lambda w h
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ (H+lambda)/2) (sq_nonneg (w+G/(H+lambda)))]
  · constructor
    · intro hh
      have Z : (H+lambda)/2*(w+G/(H+lambda))^2 = 0 := by linarith
      rcases mul_eq_zero.mp Z with z | z
      · linarith
      · have : w+G/(H+lambda)=0 := pow_eq_zero z
        rw [neg_div]
        linarith
    · intro hh
      rw [hh]
#print axioms exact_excess
#print axioms unique_min

end LeanMathProofs.Range1501_1550.N1521
