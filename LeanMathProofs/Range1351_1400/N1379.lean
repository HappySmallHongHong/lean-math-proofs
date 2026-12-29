import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1379
/-! UKMT Maclaurin2024 Q1. One-hour cycling challenge; first 1 km in t minutes, next 15 km in 36 minutes; both predictions d of remaining distance based on average speed agree.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
theorem classify (t d : ℝ) (ht : 0<t) (_ht' : t<24)
    (h1 : d=(60-t)/t) (h2 : d=16*(24-t)/(t+36)) :
    t=12 ∧ d=4 := by
  have ht36 : 0<t+36 := by linarith
  have h : (60-t)/t=16*(24-t)/(t+36) := h1.symm.trans h2
  field_simp [ne_of_gt ht,ne_of_gt ht36] at h
  have hz : (t-12)^2=0 := by nlinarith only [h]
  have ht12 : t=12 := by nlinarith [sq_nonneg (t-12)]
  exact ⟨ht12,by rw [ht12] at h1; norm_num at h1; exact h1⟩
#print axioms classify
end LeanMathProofs.Range1351_1400.N1379
