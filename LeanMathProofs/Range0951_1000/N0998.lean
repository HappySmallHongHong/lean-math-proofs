import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Central reversible rings, Köse–Üngör–Halıcıoğlu–Harmancı (2014),
A generalization of reversible rings, DOI 10.22099/IJSTS.2014.1903.
The zero reversed product need only be central; derive central idempotents,
direct finiteness, and the reversible conclusion for reduced rings. -/
namespace LeanMathProofs.Range0951_1000.N0998
def Central {R : Type*} [Ring R] (x : R) := ∀ r : R, x*r=r*x
def Laws (R : Type*) [Ring R] := ∀ a b : R, a*b=0 → Central (b*a)
theorem idempotentCentral {R : Type*} [Ring R] (H : Laws R) (e : R) (he : e*e=e) : Central e := by
  intro r
  have h1 : (1-e)*(e*r)=0 := by calc
    (1-e)*(e*r)=(e-e*e)*r:=by noncomm_ring
    _=0:=by rw [he,sub_self,zero_mul]
  have h2 : (r*e)*(1-e)=0 := by calc
    (r*e)*(1-e)=r*(e-e*e):=by noncomm_ring
    _=0:=by rw [he,sub_self,mul_zero]
  have c1:=H (1-e) (e*r) h1 e
  have c2:=H (r*e) (1-e) h2 e
  have v1 : e*r*(1-e)=0 := by
    have a : (e*r*(1-e))*e=0 := by calc
      (e*r*(1-e))*e=e*r*(e-e*e):=by noncomm_ring
      _=0:=by rw [he,sub_self,mul_zero]
    have b : e*(e*r*(1-e))=e*r*(1-e) := by
      simp only [← mul_assoc,he]
    rw [a,b] at c1
    exact c1.symm
  have v2 : (1-e)*(r*e)=0 := by
    have a : ((1-e)*(r*e))*e=(1-e)*(r*e) := by
      calc
        ((1-e)*(r*e))*e=(1-e)*(r*(e*e)):=by noncomm_ring
        _=(1-e)*(r*e):=by rw [he]
    have b : e*((1-e)*(r*e))=0 := by calc
      e*((1-e)*(r*e))=(e-e*e)*(r*e):=by noncomm_ring
      _=0:=by rw [he,sub_self,zero_mul]
    rw [a,b] at c2
    exact c2
  calc
    e*r = e*r*e + e*r*(1-e) := by noncomm_ring
    _ = e*r*e := by rw [v1,add_zero]
    _ = e*r*e + (1-e)*(r*e) := by rw [v2,add_zero]
    _ = r*e := by noncomm_ring
theorem directlyFinite {R : Type*} [Ring R] (H : Laws R) (a b : R) (h : a*b=1) : b*a=1 := by
  have e : (b*a)*(b*a)=b*a := by calc
    (b*a)*(b*a)=b*(a*b)*a:=by noncomm_ring
    _=b*a:=by rw [h,mul_one]
  have c:=idempotentCentral H (b*a) e a
  have ca : a*(b*a)=a := by calc
    a*(b*a)=(a*b)*a:=by noncomm_ring
    _=a:=by rw [h,one_mul]
  rw [ca] at c
  calc
    b*a=(b*a)*(a*b):=by rw [h,mul_one]
    _=((b*a)*a)*b:=by noncomm_ring
    _=a*b:=by rw [c]
    _=1:=h
theorem reducedReversible {R : Type*} [Ring R] (a b : R)
    (red : ∀ x : R, x*x=0 → x=0) (h : a*b=0) : b*a=0 := by
  apply red
  calc
    b*a*(b*a)=b*(a*b)*a:=by noncomm_ring
    _=0:=by rw [h,mul_zero,zero_mul]
theorem commutativeModel {R : Type*} [CommRing R] : Laws R := by
  intro _ _ _ r
  exact mul_comm _ r
theorem model : Laws (ZMod 4) ∧ IsNilpotent (2 : ZMod 4) ∧ (2 : ZMod 4) ≠ 0 :=
  ⟨commutativeModel,⟨2,by decide⟩,by decide⟩
#print axioms idempotentCentral
#print axioms directlyFinite
#print axioms reducedReversible
#print axioms model
end LeanMathProofs.Range0951_1000.N0998
