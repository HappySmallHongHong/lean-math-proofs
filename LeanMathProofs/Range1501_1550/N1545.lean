import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1545

-- Güngör et al., JIS 29 (2026), theorem 5(i), alternating recurrence.
theorem alternating_padovan_six_step (P : ℕ → ℝ) (a b c : ℝ)
    (h : ∀ n, P (n+3) = (if (n+3)%2 = 0 then a else b)*P (n+1)+c*P n)
    (n : ℕ) :
    P (n+6) = (a+b)*P (n+4)-a*b*P (n+2)+c^2*P n := by
  have h3 := h n
  have h4 := h (n+1)
  have h6 := h (n+3)
  have h5 := h (n+2)
  have he : (n+3)%2 = 0 ∨ (n+3)%2 = 1 := by omega
  rcases he with he | ho
  · have he6 : (n+3+3)%2 ≠ 0 := by omega
    have he4 : (n+1+3)%2 ≠ 0 := by omega
    rw [he, if_pos rfl] at h3
    rw [if_neg he6] at h6
    rw [if_neg he4] at h4
    -- n+6 and n+4 same parity. Need derive P(n+4)=bP(n+2)+cP(n+1) and P(n+3)=aP(n+1)+cP(n).
    simp only [show n+3+3=n+6 by omega, show n+3+1=n+4 by omega,
      show n+1+3=n+4 by omega,show n+1+1=n+2 by omega] at h6 h4
    linear_combination h6 + c*h3 - a*h4
  · have hn : (n+3)%2 ≠ 0 := by omega
    have he6 : (n+3+3)%2 = 0 := by omega
    have he4 : (n+1+3)%2 = 0 := by omega
    rw [if_neg hn] at h3
    rw [if_pos he6] at h6
    rw [if_pos he4] at h4
    simp only [show n+3+3=n+6 by omega, show n+3+1=n+4 by omega,
      show n+1+3=n+4 by omega,show n+1+1=n+2 by omega] at h6 h4
    linear_combination h6 + c*h3 - b*h4

#print axioms alternating_padovan_six_step

end LeanMathProofs.Range1501_1550.N1545
