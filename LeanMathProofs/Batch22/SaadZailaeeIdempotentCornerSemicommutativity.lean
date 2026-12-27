import Mathlib.Tactic
namespace SaadZailaeeIdempotentCornerSemicommutativity
variable {R : Type*} [Ring R]
def ISemi (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b ≠ 0 → (a*b)*(a*b)=a*b →
    ∀ r : R, (1-a*b)*a*r*b*(1-a*b)=0
/-- Saad–Zailaee, Mathematics 2026, 1837, Proposition 4.
The corner eRe is represented by e*a=a=a*e. -/
theorem corner (h : ISemi R) (e : R) (he : e*e=e) (hne : e≠1)
    (a b r : R) (ae : a*e=a) (ea : e*a=a)
    (be : b*e=b) (eb : e*b=b) (hab : a*b=0) : a*r*b=0 := by
  have hc : (a+1-e)*(b+1-e)=1-e := by
    calc
      _ = a*b + a-a*e + b-e*b+1-e-e+e*e := by noncomm_ring
      _ = _ := by rw [hab,ae,eb,he]; abel
  have hne' : (a+1-e)*(b+1-e) ≠ 0 := by
    rw [hc]; intro hz; exact hne (sub_eq_zero.mp hz).symm
  have hi : (1-e)*(1-e)=1-e := by
    calc
      _ = 1-e-e+e*e := by noncomm_ring
      _ = _ := by rw [he]; abel
  have hzero := h (a+1-e) (b+1-e) hne' (by rw [hc,hi]) r
  rw [hc] at hzero
  have h1 : e*(a+1-e)=a := by
    calc
      _=e*a+e-e*e := by noncomm_ring
      _=a := by rw [ea,he]; abel
  have h2 : (b+1-e)*e=b := by
    calc
      _=b*e+e-e*e := by noncomm_ring
      _=b := by rw [be,he]; abel
  calc
    a*r*b = (e*(a+1-e))*r*((b+1-e)*e) := by rw [h1,h2]
    _ = (1-(1-e))*(a+1-e)*r*(b+1-e)*(1-(1-e)) := by noncomm_ring
    _ = 0 := hzero
#print axioms corner
end SaadZailaeeIdempotentCornerSemicommutativity
