import Mathlib
namespace LeanMathProofs.Range1651_1700.N1669
/- Bera et al., EJGTA 14(1) Theorem 3.3: edge bound for stepwise
irregular bipartite order. For equal sides, complete bipartite
degrees would be equal, so one edge is missing; this premise is explicit. -/
theorem balanced_edge_bound (a b p : ℕ) (h : p ≤ a*b)
    (hbal : a=b → p<a*b) : 4*p+1 ≤ (a+b)^2 := by
  by_cases he : a=b
  · have hlt := hbal he
    subst b
    nlinarith
  · have hd : 1 ≤ (a:ℤ)-(b:ℤ) ∨ 1 ≤ (b:ℤ)-(a:ℤ) := by omega
    rcases hd with hd|hd
    · have hh : 1 ≤ ((a:ℤ)-(b:ℤ))^2 := by nlinarith [sq_nonneg ((a:ℤ)-b-1)]
      exact_mod_cast (show 4*(p:ℤ)+1 ≤ ((a:ℤ)+b)^2 by nlinarith)
    · have hh : 1 ≤ ((b:ℤ)-(a:ℤ))^2 := by nlinarith [sq_nonneg ((b:ℤ)-a-1)]
      exact_mod_cast (show 4*(p:ℤ)+1 ≤ ((a:ℤ)+b)^2 by nlinarith)

theorem odd_complete_bipartite_attains (k : ℕ) :
    4*(k*(k+1))+1 = (k+(k+1))^2 := by ring

#print axioms balanced_edge_bound
#print axioms odd_complete_bipartite_attains
end LeanMathProofs.Range1651_1700.N1669
