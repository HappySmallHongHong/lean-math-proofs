import Mathlib.Tactic
namespace Batch24.ArithmeticPolygonParametrization
open scoped BigOperators
-- INTEGERS 26 (2026) A1, parameterized solutions p.3 and Theorem 2 existence part.
def P (n : ℤ) := n*(n+1)*(2*n+1)
theorem solution (k : ℤ) (hk : 1≤k) :
    let a:=2*k^2+k-1; let b:=2*k^2+2*k; let c:=2*k^2+3*k
    0<a+1 ∧ a+1<b ∧ b<c ∧ c-a=2*k+1 ∧ P a+P c=2*P b := by
  dsimp only
  refine ⟨?_,?_,?_,by ring,?_⟩
  · nlinarith [sq_nonneg k]
  · nlinarith
  · linarith
  · unfold P;ring
theorem existence (N : ℤ) (hN : 3≤N) (ho : N%2=1) :
    ∃ a b c : ℤ,0<a+1 ∧ a+1<b ∧ b<c ∧ c-a=N ∧ P a+P c=2*P b := by
  let k:=N/2
  have hk : 1≤k := by dsimp [k];omega
  have H:=solution k hk
  obtain ⟨ha,hb,hc,hd,he⟩:=H
  refine ⟨_,_,_,ha,hb,hc,?_,he⟩
  dsimp [k] at hd
  omega
#print axioms solution
#print axioms existence
end Batch24.ArithmeticPolygonParametrization
