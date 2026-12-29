import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic
/-! Markov–Tuganbaev, Centrally essential rings, DOI 10.4213/dm1486,
https://arxiv.org/abs/1712.02133, unital associative formulation:
every nonzero element admits a central multiplier with nonzero central
product. Prove the centrality of idempotents and the commutative model. -/
namespace LeanMathProofs.Range0951_1000.N0999
def Central {R : Type*} [Ring R] (x : R) := ∀ r : R, x*r=r*x
def Laws (R : Type*) [Ring R] := ∀ x : R, x≠0 →
    ∃ c : R, Central c ∧ Central (x*c) ∧ x*c≠0
theorem offDiagonalZero {R : Type*} [Ring R] (H : Laws R) (e r : R) (he : e*e=e) :
    e*r*(1-e)=0 := by
  by_contra hn
  obtain ⟨c,hc,hxc,hne⟩:=H _ hn
  have t1 : (e*r*(1-e))*c*e=0 := by
    calc
      (e*r*(1-e))*c*e=(e*r)*(1-e)*(c*e):=by noncomm_ring
      _=(e*r)*(1-e)*(e*c):=by rw [hc e]
      _=e*r*(e-e*e)*c:=by noncomm_ring
      _=0:=by rw [he,sub_self,mul_zero,zero_mul]
  have t2 : e*((e*r*(1-e))*c)=(e*r*(1-e))*c := by
    calc
      e*((e*r*(1-e))*c)=(e*e)*r*(1-e)*c:=by noncomm_ring
      _=e*r*(1-e)*c:=by rw [he]
  exact hne (by simpa only [t1,t2] using (hxc e).symm)
theorem idempotentCentral {R : Type*} [Ring R] (H : Laws R) (e : R) (he : e*e=e) :
    Central e := by
  intro r
  have h1:=offDiagonalZero H e r he
  have he' : (1-e)*(1-e)=1-e := by
    calc
      (1-e)*(1-e)=1-e-e+e*e := by noncomm_ring
      _=1-e := by rw [he]; noncomm_ring
  have h2:=offDiagonalZero H (1-e) r he'
  have h3 : (1-e)*r*e=0 := by simpa only [sub_sub_cancel] using h2
  calc
    e*r=e*r*e+e*r*(1-e):=by noncomm_ring
    _=e*r*e:=by rw [h1,add_zero]
    _=e*r*e+(1-e)*r*e:=by rw [h3,add_zero]
    _=r*e:=by noncomm_ring
theorem everyCentralUnitProduct {R : Type*} [Ring R] (x c d : R)
    (hc : Central c) (h : Central (x*c)) (hcd : c*d=1) : Central x := by
  intro r
  have cdr : c*(d*r)=r := by rw [← mul_assoc,hcd,one_mul]
  have cdr' : c*(r*d)=r := by calc
    c*(r*d)=(c*r)*d:=by noncomm_ring
    _=(r*c)*d:=by rw [hc r]
    _=r:=by rw [mul_assoc,hcd,mul_one]
  calc
    x*r=(x*c)*(r*d):=by rw [mul_assoc,cdr']
    _=r*((x*c)*d):=by rw [← mul_assoc, h r]; noncomm_ring
    _=r*x:=by rw [mul_assoc x c d,hcd,mul_one]
theorem commutativeModel {R : Type*} [CommRing R] : Laws R := by
  intro x hx
  refine ⟨1,?_,?_,by simpa using hx⟩ <;> intro r <;> exact mul_comm _ r
theorem model : Laws (ZMod 4) ∧ IsNilpotent (2 : ZMod 4) ∧ (2 : ZMod 4) ≠ 0 :=
  ⟨commutativeModel,⟨2,by decide⟩,by decide⟩
#print axioms offDiagonalZero
#print axioms idempotentCentral
#print axioms everyCentralUnitProduct
#print axioms model
end LeanMathProofs.Range0951_1000.N0999
