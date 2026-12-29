import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1268
variable {R : Type*} [Ring R]
def IReduced (R : Type*) [Ring R] : Prop :=
  ∀ a : R, a*a ≠ 0 → (a*a)*(a*a)=a*a → a*a*a=a
def IRev (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b≠0 → (a*b)*(a*b)=a*b → (b*a)*(b*a)=b*a
/-- Saad–Zailaee, Mathematics 2026, 1837, Proposition 5. -/
theorem reduction_implies_reversibility (h : IReduced R) : IRev R := by
  intro a b hne hi
  have he : (b*a)*(b*a)*(b*a)=(b*a)*(b*a) := by
    calc
      _=b*((a*b)*(a*b))*a := by noncomm_ring
      _=b*(a*b)*a := by rw [hi]
      _=_ := by noncomm_ring
  have hne' : (b*a)*(b*a) ≠ 0 := by
    intro hz
    apply hne
    calc
      a*b = (a*b)*(a*b)*(a*b) := by rw [hi,hi]
      _ = a*((b*a)*(b*a))*b := by noncomm_ring
      _ = 0 := by rw [hz,mul_zero,zero_mul]
  have hid : ((b*a)*(b*a))*((b*a)*(b*a))=(b*a)*(b*a) := by
    calc
      _ = ((b*a)*(b*a)*(b*a))*(b*a) := by noncomm_ring
      _ = _ := by rw [he,he]
  exact he.symm.trans (h (b*a) hne' hid)
#print axioms reduction_implies_reversibility
end LeanMathProofs.Range1251_1300.N1268
