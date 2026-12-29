import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Subba–Subedi, Nil-reversible rings, arXiv:2102.11512, Definition 2.1 and
Proposition 2.4 (1), (3), https://arxiv.org/pdf/2102.11512#page=3 .
Unital associative ring, equality of left and right annihilators for every
nilpotent element. We derive centrality of idempotents and the stronger
explicit cubic vanishing underlying weak semicommutativity. -/
namespace LeanMathProofs.Range0901_0950.N0908
def Laws (R : Type*) [Ring R] : Prop :=
  ∀ a : R, IsNilpotent a → ∀ b : R, a*b=0 ↔ b*a=0

theorem idempotentsCentral {R : Type*} [Ring R] (h : Laws R)
    (e : R) (he : e*e=e) (x : R) : e*x=x*e := by
  let u := e*x-e*x*e
  have hue : u*e=0 := by
    dsimp [u]
    calc
      (e*x-e*x*e)*e = e*x*e-e*x*(e*e) := by noncomm_ring
      _ = 0 := by rw [he]; simp
  have heu : e*u=u := by
    dsimp [u]
    calc
      e*(e*x-e*x*e) = (e*e)*x-(e*e)*x*e := by noncomm_ring
      _ = e*x-e*x*e := by rw [he]
  have hu2 : u^2=0 := by
    calc
      u^2=u*u := by rw [pow_two]
      _=u*(e*u) := congrArg (fun z => u*z) heu.symm
      _=(u*e)*u := by rw [mul_assoc]
      _=0 := by rw [hue]; simp
  have hu : u=0 := by
    rw [← heu]
    exact (h u ⟨2,hu2⟩ e).mp hue
  let v := x*e-e*x*e
  have hev : e*v=0 := by
    dsimp [v]
    calc
      e*(x*e-e*x*e) = e*x*e-(e*e)*x*e := by noncomm_ring
      _ = 0 := by rw [he]; simp
  have hve : v*e=v := by
    dsimp [v]
    calc
      (x*e-e*x*e)*e = x*(e*e)-e*x*(e*e) := by noncomm_ring
      _ = x*e-e*x*e := by rw [he]
  have hv2 : v^2=0 := by
    calc
      v^2=v*v := by rw [pow_two]
      _=(v*e)*v := congrArg (fun z => z*v) hve.symm
      _=v*(e*v) := by rw [mul_assoc]
      _=0 := by rw [hev]; simp
  have hv : v=0 := by
    rw [← hve]
    exact (h v ⟨2,hv2⟩ e).mpr hev
  change e*x-e*x*e=0 at hu
  change x*e-e*x*e=0 at hv
  rw [sub_eq_zero] at hu hv
  exact hu.trans hv.symm

theorem cubeVanishing {R : Type*} [Ring R] (h : Laws R)
    (a b r : R) (hab : a*b=0) : (a*r*b)^3=0 := by
  have hb : (b*a)^2=0 := by
    rw [pow_two]
    calc
      b*a*(b*a)=b*(a*b)*a := by noncomm_ring
      _=0 := by rw [hab]; simp
  have hz : (r*(b*a))*(b*a)=0 := by
    rw [mul_assoc,← pow_two,hb,mul_zero]
  have he : (b*a)*(r*(b*a))=0 := (h (b*a) ⟨2,hb⟩ (r*(b*a))).mpr hz
  calc
    (a*r*b)^3=(a*r)*((b*a)*(r*(b*a)))*(r*b) := by noncomm_ring
    _=0 := by rw [he]; simp

theorem weaklySemicommutative {R : Type*} [Ring R] (h : Laws R)
    (a b r : R) (hab : a*b=0) : IsNilpotent (a*r*b) :=
  ⟨3,cubeVanishing h a b r hab⟩
theorem commutativeModel (R : Type*) [CommRing R] : Laws R := by
  intro a _ b
  rw [mul_comm a b]
theorem concreteModel : Laws (ZMod 4) ∧ (2 : ZMod 4) ≠ 0 ∧ IsNilpotent (2 : ZMod 4) :=
  ⟨commutativeModel _,by decide,⟨2,by decide⟩⟩
#print axioms idempotentsCentral
#print axioms cubeVanishing
#print axioms weaklySemicommutative
#print axioms concreteModel
end LeanMathProofs.Range0901_0950.N0908
