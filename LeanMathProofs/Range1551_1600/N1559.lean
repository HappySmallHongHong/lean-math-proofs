import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1559

-- Bickle, DML 18 (2026), Corollary 2.1, edge-class decomposition of near-k-star irregularity.
theorem edgeClassFormula (n k c : ℝ) (_hk:0≤k) (_hc:0≤c) (hn:k+c+1≤n) (hstar : c=0 ∨ 1≤c) :
    k*c*|n-1-(k+1)| + k*|n-1-(k+c)| +
      k*(n-k-c-1)*|n-1-k| + c*|k+c-(k+1)| =
      k*(n-k)*(n-k-1) + c*(c-2*k-1) := by
  rcases hstar with rfl|hstar
  · simp
    rw [abs_of_nonneg (by linarith : 0≤n-1-k)]
    ring
  · rw [abs_of_nonneg (by linarith : 0≤n-1-(k+1)),
       abs_of_nonneg (by linarith : 0≤n-1-(k+c)),
       abs_of_nonneg (by linarith : 0≤n-1-k),
       abs_of_nonneg (by linarith : 0≤k+c-(k+1))]
    ring

#print axioms edgeClassFormula

end LeanMathProofs.Range1551_1600.N1559
