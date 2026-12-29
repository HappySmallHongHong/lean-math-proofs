import Mathlib.Tactic
/-! CMS COMC 2009 B3(c), exam p.4.
https://cms.math.ca/wp-content/uploads/2024/06/comc2009-exam-en.pdf#page=4 -/
namespace LeanMathProofs.Range1151_1200.N1176
theorem no_fixed (p q:ℝ→ℝ)
    (comm:∀ x,p (q x)=q (p x))
    (he:∀ x,2*(q (p x))^4+2=(p x)^4+(p x)^3) :
    ∀ x,q x≠x := by
  intro x hx
  have hc:=comm x
  rw [hx] at hc
  have h:=he x
  rw [←hc] at h
  generalize ht:p x=t at h
  by_cases h0:t≤0
  · have hh : t^3≤0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h0]
    nlinarith [sq_nonneg (t^2)]
  · by_cases h1:t≤1
    · have hh : t^3≤1 := by
        have hs : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤t+1 by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg t)]
      nlinarith [sq_nonneg (t^2)]
    · have hh : 0≤t^3*(t-1) := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      nlinarith
#print axioms no_fixed
end LeanMathProofs.Range1151_1200.N1176
