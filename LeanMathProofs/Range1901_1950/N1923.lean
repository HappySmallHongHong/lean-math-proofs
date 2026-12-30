import Mathlib
/-! Dehgardi–Gutman DML14 (2024), Lemma2.3 p91. Integer-exponent edge-degree product for arbitrary spider degree multiplicities, exactly Δ^Δ 4^(n−Δ−1). General real exponent not asserted. -/
namespace LeanMathProofs.Range1901_1950.N1923
theorem edge_product (d k t : ℕ) (hk:k≤d) :
 d^k*(2*d)^(d-k)*2^(d-k)*4^t = d^d*4^(d-k+t) := by
 calc
  d^k*(2*d)^(d-k)*2^(d-k)*4^t = (d^k*d^(d-k)) * (2^(d-k)*2^(d-k)) * 4^t := by rw [mul_pow]; ring
  _ = d^(k+(d-k))*((2*2)^(d-k))*4^t := by rw [pow_add,mul_pow]
  _ = d^d*4^(d-k+t) := by rw [show k+(d-k)=d by omega, pow_add]; norm_num; ring
theorem spider_index (d k n : ℕ) (hk:k≤d) (hn:2*d-k+1≤n) :
 d^k*(2*d)^(d-k)*2^(d-k)*4^(n-(2*d-k+1)) = d^d*4^(n-d-1) := by
 rw [edge_product d k _ hk]
 have h : d-k+(n-(2*d-k+1))=n-d-1 := by omega
 rw [h]
theorem sample : (3:ℕ)^1*6^2*2^2*4^1=3^3*4^3 := by decide
#print axioms LeanMathProofs.Range1901_1950.N1923.edge_product
#print axioms LeanMathProofs.Range1901_1950.N1923.spider_index
#print axioms LeanMathProofs.Range1901_1950.N1923.sample
end LeanMathProofs.Range1901_1950.N1923
