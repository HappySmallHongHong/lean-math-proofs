import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1557

-- Chalebgwa, DML 18 (2026), Lemma 3.1, large-order case a,b≥2.
theorem ore_large_order_numeric (N p q : ℝ) (hp : 3≤p) (hq:5≤q) (hN:105≤N)
    :
    (N+1)/2 ≤ N*(1-1/p)*(1-1/q)-3 := by
  have pp : 0 < p := by linarith
  have pq : 0 < q := by linarith
  have h3 : 1/p ≤ (1:ℝ)/3 := by
    apply (div_le_div_iff₀ pp (by norm_num : (0:ℝ)<3)).2
    linarith
  have h5 : 1/q ≤ (1:ℝ)/5 := by
    apply (div_le_div_iff₀ pq (by norm_num : (0:ℝ)<5)).2
    linarith
  have hprod : (2:ℝ)/3*(4/5) ≤ (1-1/p)*(1-1/q) := by
    apply mul_le_mul <;> linarith
  have hm := mul_le_mul_of_nonneg_left hprod (by linarith : 0≤N)
  linarith

#print axioms ore_large_order_numeric

end LeanMathProofs.Range1551_1600.N1557
