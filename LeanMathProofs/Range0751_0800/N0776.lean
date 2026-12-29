import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0776
def GWS (R : Type*) [Ring R] : Prop :=
  ∀ a b c : R, a*b*c=0 → IsNilpotent (b*a*c)
/-- gws implies directly finite, with no commutativity hypothesis. -/
theorem directly_finite {R : Type*} [Ring R] (h : GWS R)
    (a b : R) (hab : a*b=1) : b*a=1 := by
  let e := 1-b*a
  have he : a*e=0 := by
    dsimp [e]
    calc
      a*(1-b*a) = a-(a*b)*a := by noncomm_ring
      _ = 0 := by rw [hab,one_mul,sub_self]
  have hnil : IsNilpotent e := by
    have hn := h a e b (by rw [he,zero_mul])
    rw [mul_assoc,hab,mul_one] at hn
    exact hn
  have hidem : IsIdempotentElem e := by
    unfold IsIdempotentElem
    dsimp [e]
    calc
      (1-b*a)*(1-b*a) = 1-b*a-b*a+b*(a*b)*a := by noncomm_ring
      _ = 1-b*a := by rw [hab,mul_one]; noncomm_ring
  have hz := hidem.eq_zero_of_isNilpotent hnil
  exact (sub_eq_zero.mp hz).symm
theorem commutative_model (R : Type*) [CommRing R] : GWS R := by
  intro a b c h
  have e : b*a*c=0 := by simpa [mul_comm a b] using h
  rw [e]
  exact IsNilpotent.zero
theorem model : GWS (ZMod 4) := commutative_model _
theorem model_has_nilpotent : (2:ZMod 4)≠0 ∧ IsNilpotent (2:ZMod 4) := by
  exact ⟨by decide,⟨2,by decide⟩⟩
#print axioms directly_finite
#print axioms commutative_model
#print axioms model
#print axioms model_has_nilpotent
end LeanMathProofs.Range0751_0800.N0776
