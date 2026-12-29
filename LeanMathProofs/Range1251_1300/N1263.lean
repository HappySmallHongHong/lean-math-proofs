import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1263
variable {R : Type*} [Ring R]
def Axis (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 →
    (∀ r : R, ∃ s : R, a*r*b=b*s*a) ∧
    (∀ r : R, ∃ s : R, b*r*a=a*s*b)
/-- Saad–Zailaee, On Axis-Reversible Rings, Proposition 5. -/
theorem central_idempotents (h : Axis R) (e r : R) (he : e*e=e) : e*r=r*e := by
  have hz : e*(1-e)=0 := by
    calc
      _=e-e*e := by noncomm_ring
      _=0 := by rw [he,sub_self]
  obtain ⟨s,hs⟩ := (h e (1-e) hz).1 r
  obtain ⟨t,ht⟩ := (h e (1-e) hz).2 r
  have h1 : e*r*(1-e)=0 := by
    calc
      _=e*(e*r*(1-e)) := by rw [← mul_assoc,← mul_assoc,he]
      _=e*((1-e)*s*e) := by rw [hs]
      _= (e*(1-e))*s*e := by noncomm_ring
      _=0 := by rw [hz,zero_mul,zero_mul]
  have h2 : (1-e)*r*e=0 := by
    calc
      _=((1-e)*r*e)*e := by rw [mul_assoc ((1-e)*r),he]
      _=(e*t*(1-e))*e := by rw [ht]
      _=e*t*((1-e)*e) := by noncomm_ring
      _=0 := by
        have hh : (1-e)*e=0 := by
          calc
            _=e-e*e := by noncomm_ring
            _=0 := by rw [he,sub_self]
        rw [hh,mul_zero]
  calc
    e*r = e*r*e + e*r*(1-e) := by noncomm_ring
    _ = e*r*e := by rw [h1,add_zero]
    _ = e*r*e + (1-e)*r*e := by rw [h2,add_zero]
    _ = r*e := by noncomm_ring
#print axioms central_idempotents
end LeanMathProofs.Range1251_1300.N1263
