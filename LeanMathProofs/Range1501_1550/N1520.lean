import Mathlib

/-! Inversion of binomial score inequality: completed square and exact interval characterization; not an actual coverage guarantee.
Source: https://www.barestatistics.nl/uploads/1/1/7/9/11797954/wilson_1927.pdf#page=3 (Wilson 1927 score quadratic inversion). -/
namespace LeanMathProofs.Range1501_1550.N1520

noncomputable def center (n p z : ℝ) := (n*p+z^2/2)/(n+z^2)
noncomputable def radiusSq (n p z : ℝ) := (z^2*(n*p*(1-p)+z^2/4))/(n+z^2)^2
theorem score_inversion (n p z x : ℝ) (hn : 0 < n) :
    n*(p-x)^2 ≤ z^2*x*(1-x) ↔
      (x-center n p z)^2 ≤ radiusSq n p z := by
  have H : 0 < n+z^2 := by positivity
  have E : (n+z^2)*((x-center n p z)^2-radiusSq n p z) =
      n*(p-x)^2-z^2*x*(1-x) := by
    unfold center radiusSq
    field_simp
    ring
  constructor
  · intro hh
    have J : (n+z^2)*((x-center n p z)^2-radiusSq n p z) ≤ 0 := by linarith
    by_contra hn
    have K := mul_pos H (sub_pos.mpr (lt_of_not_ge hn))
    linarith
  · intro hh
    have J := mul_nonpos_of_nonneg_of_nonpos H.le (sub_nonpos.mpr hh)
    linarith
#print axioms score_inversion

end LeanMathProofs.Range1501_1550.N1520
