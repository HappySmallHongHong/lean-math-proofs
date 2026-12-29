import Mathlib
/-! Gokcesu & Gokcesu 2023, section V.A, traditional Piyavskii–Shubert interval candidate.
Source: https://arxiv.org/pdf/2108.10859#page=4
Certified two-endpoint Lipschitz lower envelope minimum and candidate placement. -/
namespace LeanMathProofs.Range1501_1550.N1511
noncomputable def candidate (l r fl fr L : ℝ) := (l+r)/2+(fl-fr)/(2*L)
noncomputable def score (l r fl fr L : ℝ) := (fl+fr-L*(r-l))/2
noncomputable def lowerEnvelope (l r fl fr L x : ℝ) := max (fl-L*(x-l)) (fr-L*(r-x))
theorem candidate_inside_and_optimal (l r fl fr L : ℝ) (hL : 0 < L) (_hlr : l ≤ r)
    (h : |fl-fr| ≤ L*(r-l)) :
    l ≤ candidate l r fl fr L ∧ candidate l r fl fr L ≤ r ∧
    lowerEnvelope l r fl fr L (candidate l r fl fr L) = score l r fl fr L ∧
    ∀ x : ℝ, score l r fl fr L ≤ lowerEnvelope l r fl fr L x := by
  have H1 : 0 < 2*L := by positivity
  have B1 : -L*(r-l) ≤ fl-fr := by linarith [neg_le_abs (fl-fr)]
  have B2 : fl-fr ≤ L*(r-l) := (le_abs_self _).trans h
  refine ⟨?_,?_,?_,?_⟩
  · unfold candidate
    have E : (l-r)/2 ≤ (fl-fr)/(2*L) := (le_div_iff₀ H1).2 (by nlinarith)
    linarith
  · unfold candidate
    have E : (fl-fr)/(2*L) ≤ (r-l)/2 := (div_le_iff₀ H1).2 (by nlinarith)
    linarith
  · have A : fl-L*(candidate l r fl fr L-l) = score l r fl fr L := by
      unfold candidate score
      field_simp
      ring
    have B : fr-L*(r-candidate l r fl fr L) = score l r fl fr L := by
      unfold candidate score
      field_simp
      ring
    simp [lowerEnvelope,A,B]
  · intro x
    unfold score lowerEnvelope
    have A := le_max_left (fl-L*(x-l)) (fr-L*(r-x))
    have B := le_max_right (fl-L*(x-l)) (fr-L*(r-x))
    linarith
theorem envelope_certifies (l r fl fr L x fx : ℝ) (hl : l ≤ x) (hr : x ≤ r)
    (hleft : |fx-fl| ≤ L*|x-l|) (hright : |fx-fr| ≤ L*|r-x|) :
    lowerEnvelope l r fl fr L x ≤ fx := by
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hleft
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hright
  unfold lowerEnvelope
  exact max_le (by linarith [neg_le_abs (fx-fl)]) (by linarith [neg_le_abs (fx-fr)])
#print axioms envelope_certifies
#print axioms candidate_inside_and_optimal
end LeanMathProofs.Range1501_1550.N1511
