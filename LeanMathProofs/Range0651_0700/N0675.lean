import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0675
/-- Fakieh–Nauman, Reversible Rings with Involutions and Some Minimalities
(2013), definition following Proposition 2, DOI 10.1155/2013/650702.
An involution is an additive anti-automorphism of period two. -/
structure Laws (R : Type*) [NonUnitalRing R] where
  s : R → R
  involutive : ∀ a, s (s a)=a
  add : ∀ a b, s (a+b)=s a+s b
  mul : ∀ a b, s (a*b)=s b*s a
  reverse : ∀ a b, a*b=0 → b*s a=0
variable {R : Type*} [NonUnitalRing R]
theorem star_zero (L : Laws R) : L.s 0=0 := by
  have h := L.add 0 0
  rw [zero_add] at h
  exact add_left_cancel (show L.s 0+0=L.s 0+L.s 0 by simpa using h).symm
theorem reversible (L : Laws R) (a b : R) (h : a*b=0) : b*a=0 := by
  have h1 := L.reverse a b h
  have h2 := L.reverse b (L.s a) h1
  have h3 := congrArg L.s h2
  rwa [L.mul,L.involutive,L.involutive,star_zero L] at h3
theorem star_right_stable (L : Laws R) (a b : R) (h : a*b=0) : a*L.s b=0 :=
  L.reverse b a (reversible L a b h)
theorem semicommutative (L : Laws R) (a b : R) (h : a*b=0) (r : R) :
    a*r*b=0 := by
  have h1 := reversible L a b h
  have h2 : b*(a*r)=0 := by rw [← mul_assoc,h1,zero_mul]
  exact reversible L b (a*r) h2
theorem symmetric (L : Laws R) (a b c : R) (h : a*b*c=0) : a*c*b=0 := by
  have h1 : a*L.s c*L.s b=0 := by
    rw [mul_assoc,← L.mul b c]
    apply star_right_stable L a (b*c)
    rwa [← mul_assoc]
  have h2 : L.s b*a*L.s c=0 := by
    have hh := reversible L (a*L.s c) (L.s b) h1
    rwa [←mul_assoc] at hh
  have h3 : L.s b*a*c=0 := by
    have hh := star_right_stable L (L.s b*a) (L.s c) h2
    rwa [L.involutive] at hh
  have h4 : c*L.s b*a=0 := by
    have hh := reversible L (L.s b*a) c h3
    rwa [← mul_assoc] at hh
  have h5 : a*c*L.s b=0 := by
    have hh := reversible L (c*L.s b) a h4
    rwa [←mul_assoc] at hh
  have hh := star_right_stable L (a*c) (L.s b) h5
  rwa [L.involutive] at hh
theorem reflexive (L : Laws R) (a b : R) (h : ∀ r, a*r*b=0) :
    ∀ r, b*r*a=0 := by
  intro r
  have hh := reversible L (a*r) b (h r)
  rw [← mul_assoc] at hh
  exact symmetric L b a r hh
def model : Laws (ZMod 4) where
  s := id
  involutive := by intro a; rfl
  add := by intro a b; rfl
  mul := by intro a b; exact mul_comm a b
  reverse := by intro a b h; simpa [mul_comm] using h
/-- The model has nonzero zero divisors, so its axiom is not vacuous. -/
theorem model_nontrivial : (2:ZMod 4)≠0 ∧ (2:ZMod 4)*2=0 := by decide
#print axioms reversible
#print axioms semicommutative
#print axioms symmetric
#print axioms reflexive
#print axioms model
#print axioms model_nontrivial
end LeanMathProofs.Range0651_0700.N0675
