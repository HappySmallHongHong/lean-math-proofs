import Mathlib

/-! One central interval contribution at alpha/2 weighting equals the sum of the two quantile pinball losses, accounting for all observation locations.
Source: https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1008618 (Eq1–2; quantile score reduction). -/
namespace LeanMathProofs.Batch26.BracherWISQuantile

noncomputable def pinball (tau q y : ℝ) := if y ≤ q then (1-tau)*(q-y) else tau*(y-q)
noncomputable def intervalScore (alpha l u y : ℝ) := u-l + (if y<l then 2/alpha*(l-y) else 0) + (if u<y then 2/alpha*(y-u) else 0)
theorem interval_quantiles (alpha l u y : ℝ) (ha : 0 < alpha) (hlu : l ≤ u) :
    alpha/2*intervalScore alpha l u y =
      pinball (alpha/2) l y + pinball (1-alpha/2) u y := by
  unfold intervalScore pinball
  split_ifs <;> (try linarith) <;> field_simp <;> ring
#print axioms interval_quantiles

end LeanMathProofs.Batch26.BracherWISQuantile
