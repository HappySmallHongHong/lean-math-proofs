import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1269
variable {R : Type*} [Ring R]
/-- Saad–Zailaee, Mathematics 2026, 1837, Proposition 9.
Primeness is its equivalent elementwise form xRy=0 implies x=0 or y=0. -/
theorem prime_inner_inverse
    (hprime : ∀ x y : R, (∀ r : R, x*r*y=0) → x=0 ∨ y=0)
    (h : ∀ a b : R, a*b≠0 → (a*b)*(a*b)=a*b →
      ∀ r : R, (1-a*b)*a*r*b*(1-a*b)=0)
    (a b : R) (hn : a*b≠0) (hi : (a*b)*(a*b)=a*b) :
    a*b*a=a ∨ b*a*b=b := by
  have hp := hprime ((1-a*b)*a) (b*(1-a*b)) (fun r => by
    calc
      _=(1-a*b)*a*r*b*(1-a*b) := by noncomm_ring
      _=0 := h a b hn hi r)
  rcases hp with hp|hp
  · left
    have h0 : a-a*b*a=0 := by
      calc
        _=(1-a*b)*a := by noncomm_ring
        _=0 := hp
    exact (sub_eq_zero.mp h0).symm
  · right
    have h0 : b-b*a*b=0 := by
      calc
        _=b*(1-a*b) := by noncomm_ring
        _=0 := hp
    exact (sub_eq_zero.mp h0).symm
#print axioms prime_inner_inverse
end LeanMathProofs.Range1251_1300.N1269
