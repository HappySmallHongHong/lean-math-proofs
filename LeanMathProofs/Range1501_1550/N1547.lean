import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1547

-- Ji–Wang–Guo, DML 18 (2026), Theorem 3.1, scalar inequality in Case 1.
theorem irregularityNecessary (n c i : ℝ) (hn : 0 < n) (hc : 1 < c) (hi : 0 < i)
    (hb : n ≤ 2*(c-1)) (h : i < Real.sqrt (n+2*c-2)-2-2*(c-1)/n) :
    1+(i+3)^2/4<c := by
  have hs : Real.sqrt (n+2*c-2)≤2*Real.sqrt (c-1) := by
    have h0 : 0≤n+2*c-2 := by linarith
    have hs1 := Real.sq_sqrt h0
    have hs2 := Real.sq_sqrt (by linarith : 0≤c-1)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    nlinarith
  have hr : (1:ℝ)≤2*(c-1)/n := (le_div_iff₀ hn).2 (by linarith)
  have ht : i+3<2*Real.sqrt (c-1) := by linarith
  have he := (sq_lt_sq₀ (by linarith : 0 ≤ i + 3) (by positivity : 0≤2*Real.sqrt (c-1))).2 ht
  have hs2 := Real.sq_sqrt (by linarith : 0≤c-1)
  nlinarith

#print axioms irregularityNecessary

end LeanMathProofs.Range1501_1550.N1547
