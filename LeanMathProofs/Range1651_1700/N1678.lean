import Mathlib
namespace LeanMathProofs.Range1651_1700.N1678
/- Curran, EJGTA 14(1), Lemma 3.2: adjacent row-pair sums
alternate between initial sum a and complement S−a.
The local face-sum recurrence is explicit. -/
theorem alternating_row_sums (a : ℕ → ℤ) (S : ℤ)
    (h : ∀ i, a i + a (i+1) = S) (i : ℕ) :
    a i = if i%2=0 then a 0 else S-a 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := h i
    by_cases hi : i%2=0
    · have hj : (i+1)%2≠0 := by omega
      simp only [if_pos hi] at ih
      simp only [if_neg hj]
      linarith
    · have hj : (i+1)%2=0 := by omega
      simp only [if_neg hi] at ih
      simp only [if_pos hj]
      linarith

theorem parity_preserving_row (a : ℕ → ℤ) (S : ℤ)
    (h : ∀ i, a i+a (i+1)=S) (i j : ℕ) (hpar : i%2=j%2) :
    a i=a j := by
  rw [alternating_row_sums a S h i, alternating_row_sums a S h j, hpar]

#print axioms alternating_row_sums
#print axioms parity_preserving_row
end LeanMathProofs.Range1651_1700.N1678
