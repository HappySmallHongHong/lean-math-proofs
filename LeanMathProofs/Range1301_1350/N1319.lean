import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1319
/-! UKMT Hamilton2024 question 1. Cycling predictions after 40 and 45 minutes at successive speeds v, v−1, v−2, same remaining time t. Original distance d.
Primary source: https://ukmt.org.uk/wp-content/uploads/2024/03/Hamilton-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
theorem classify (v t d : ℝ) :
    (d=v*t ∧ d-(2/3)*v=(v-1)*t ∧ d-(2/3)*v-(3/4)*(v-1)=(v-2)*t) ↔
    (v=9 ∧ t=6 ∧ d=54) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    have h4 : 2*v=3*t := by nlinarith only [h1,h2]
    have h5 : 3*(v-1)=4*t := by nlinarith only [h2,h3]
    have hv : v=9 := by linarith
    have ht : t=6 := by linarith
    exact ⟨hv,ht,by rw [hv,ht] at h1; norm_num at h1; exact h1⟩
  · rintro ⟨rfl,rfl,rfl⟩; norm_num
#print axioms classify
end LeanMathProofs.Range1301_1350.N1319
