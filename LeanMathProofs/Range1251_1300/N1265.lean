import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1265
variable {R : Type*} [Ring R]
def Axis (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 →
    (∀ r : R, ∃ s : R, a*r*b=b*s*a) ∧
    (∀ r : R, ∃ s : R, b*r*a=a*s*b)
/-- Saad–Zailaee, On Axis-Reversible Rings, Proposition 6;
stronger exact square-zero conclusion in its proof. -/
theorem square_zero (h : Axis R) (a b r : R) (hab : a*b=0) :
    (a*r*b)*(a*r*b)=0 := by
  obtain ⟨s,hs⟩ := (h a b hab).1 r
  rw [hs]
  calc
    _ = b*s*(a*b)*s*a := by noncomm_ring
    _ = 0 := by rw [hab,mul_zero,zero_mul,zero_mul]
#print axioms square_zero
end LeanMathProofs.Range1251_1300.N1265
