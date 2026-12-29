import Mathlib
namespace LeanMathProofs.Range1651_1700.N1674
/- Muzheve, EJGTA 14(1), Proposition 2.1 and 2.3: exact vertex,
edge and face counts from local truncation count three per degree,
handshake, cubic count and Euler relation (all explicit premises). -/
open Finset
theorem truncated_counts {V : Type*} [Fintype V] (d : V → ℕ)
    (e v' e' f' : ℕ)
    (hdeg : ∑ x : V, d x = 2*e)
    (hvertices : v' = ∑ x : V, 3*d x)
    (hcubic : 2*e' = 3*v') (heuler : v'+f'=e'+2) :
    v'=6*e ∧ e'=9*e ∧ f'=3*e+2 := by
  rw [← mul_sum, hdeg] at hvertices
  omega

theorem regular_truncated_order {V : Type*} [Fintype V] (d : V → ℕ)
    (r : ℕ) (h : ∀ v, d v=r) :
    (∑ v : V, 3*d v) = 3*r*Fintype.card V := by
  simp [h,Nat.mul_comm]

#print axioms truncated_counts
#print axioms regular_truncated_order
end LeanMathProofs.Range1651_1700.N1674
