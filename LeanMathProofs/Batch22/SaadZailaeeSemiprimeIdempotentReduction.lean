import Mathlib.Tactic
namespace SaadZailaeeSemiprimeIdempotentReduction
variable {R : Type*} [Ring R]
/-- Saad–Zailaee, Mathematics 2026, 1837, Proposition 6.
Semiprimeness is its equivalent elementwise form xRx=0 implies x=0. -/
theorem semiprime_reduction
    (hprime : ∀ x : R, (∀ r : R, x*r*x=0) → x=0)
    (h : ∀ a b : R, a*b≠0 → (a*b)*(a*b)=a*b →
      ∀ r : R, (1-a*b)*a*r*b*(1-a*b)=0)
    (a : R) (hn : a*a≠0) (hi : (a*a)*(a*a)=a*a) :
    a*a*a=a := by
  have hz : a-a*a*a=0 := by
    apply hprime
    intro r
    calc
      _ = (1-a*a)*a*r*a*(1-a*a) := by noncomm_ring
      _ = 0 := h a a hn hi r
  exact (sub_eq_zero.mp hz).symm
#print axioms semiprime_reduction
end SaadZailaeeSemiprimeIdempotentReduction
