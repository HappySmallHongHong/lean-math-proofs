import Mathlib
namespace LeanMathProofs.Range1501_1550.N1502
-- Source Theorem 1, local ratio criterion with sign ε = (-1)^n,
-- F = F_{n+2}; exact scalar sufficient condition for log-balancedness.
theorem ratio_bounds (n : ℕ) (q q' theta lam lam' R S F eps : ℝ)
    (ht : 0<theta) (htq : theta≤q) (hql : q≤lam)
    (hqp : 0<q') (hqpl : q'≤lam') (hS : 0≤S) (hF : 0<F)
    (he : -1≤eps ∧ eps≤1) (hr : q'=R+S/q)
    (hg : 0≤(R+S/lam-lam)*F^2-lam')
    (ho : 0≤(((n:ℝ)+2)*theta-((n:ℝ)+1)*R-((n:ℝ)+1)*S/theta)*F^2-((n:ℝ)+1)*lam') :
    1≤(q'/q)*(1+eps/F^2) ∧
      (q'/q)*(1+eps/F^2)≤((n:ℝ)+2)/((n:ℝ)+1) := by
  have hq : 0<q := lt_of_lt_of_le ht htq
  have hl : 0<lam := lt_of_lt_of_le hq hql
  have hn : 0<(n:ℝ)+1 := by positivity
  have hd : 0<F^2 := by positivity
  have hlower : S/lam≤S/q := div_le_div_of_nonneg_left hS hq hql
  have hupper : S/q≤S/theta := div_le_div_of_nonneg_left hS ht htq
  have hg1 : (R+S/lam-lam)*F^2≤(q'-q)*F^2 := by
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith
  have he1 : -q'≤eps*q' := by nlinarith [mul_nonneg (by linarith : 0≤eps+1) hqp.le]
  have he2 : eps*q'≤q' := by nlinarith [mul_nonneg (by linarith : 0≤1-eps) hqp.le]
  have hi : 0≤(q'-q)*F^2+eps*q' := by linarith
  have hodef : ((n:ℝ)+2)*theta-((n:ℝ)+1)*R-((n:ℝ)+1)*S/theta ≤
      ((n:ℝ)+2)*q-((n:ℝ)+1)*q' := by
    have hp : 0≤(n:ℝ)+2 := by positivity
    have H1 := mul_le_mul_of_nonneg_left htq hp
    have H2 := mul_le_mul_of_nonneg_left hupper hn.le
    rw [hr,mul_div_assoc]
    linarith
  have ho1 := mul_le_mul_of_nonneg_right hodef hd.le
  have ho2 := mul_le_mul_of_nonneg_left (le_trans he2 hqpl) hn.le
  have hii : 0≤(((n:ℝ)+2)*q-((n:ℝ)+1)*q')*F^2-((n:ℝ)+1)*(eps*q') := by linarith
  have hqF : 0<q*F^2 := mul_pos hq hd
  have H : (q'/q)*(1+eps/F^2)=q'*(F^2+eps)/(q*F^2) := by field_simp
  rw [H]
  constructor
  · apply (le_div_iff₀ hqF).mpr
    nlinarith
  · rw [div_le_div_iff₀ hqF hn]
    nlinarith
#print axioms ratio_bounds
end LeanMathProofs.Range1501_1550.N1502
