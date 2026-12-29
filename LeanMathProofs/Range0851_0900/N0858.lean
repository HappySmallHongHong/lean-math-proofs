import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic
/-! Akalan–Vaš, Classes of almost clean rings, arXiv:1305.2115,
https://arxiv.org/pdf/1305.2115#page=9, Theorem 3.1.
Commutative specialization of their abelian-ring result (their "abelian"
means central idempotents, not necessarily commutative). Regular means
non-zero-divisor on both sides, identical in a commutative ring. -/
namespace LeanMathProofs.Range0851_0900.N0858
def Regular {R : Type*} [CommRing R] (r : R) : Prop :=
  ∀ x : R, r*x=0 → x=0

def DisjointPrincipal {R : Type*} [CommRing R] (a e : R) : Prop :=
  ∀ x y : R, a*x=e*y → a*x=0

def Laws (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ e r : R, e*e=e ∧ Regular r ∧ a=e+r ∧ DisjointPrincipal a e

def Rickart (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ e : R, e*e=e ∧ ∀ x : R, a*x=0 ↔ x=e*x

theorem rickart_iff (R : Type*) [CommRing R] : Rickart R ↔ Laws R := by
  constructor
  · intro h a
    obtain ⟨e,he,ha⟩ := h a
    have hae : a*e=0 := (ha e).mpr he.symm
    refine ⟨e,a-e,he,?_,by ring,?_⟩
    · intro x hx
      have eq1 : a*x=e*x := by
        rw [sub_mul,sub_eq_zero] at hx
        exact hx
      have eq2 : e*x=0 := by
        calc
          e*x=(e*e)*x := by rw [he]
          _=e*(e*x) := by ring
          _=e*(a*x) := by rw [eq1]
          _=(a*e)*x := by ring
          _=0 := by rw [hae]; simp
      have hz : a*x=0 := eq1.trans eq2
      exact ((ha x).mp hz).trans eq2
    · intro x y hxy
      calc
        a*x=e*y := hxy
        _=(e*e)*y := by rw [he]
        _=e*(e*y) := by ring
        _=e*(a*x) := by rw [hxy]
        _=(a*e)*x := by ring
        _=0 := by rw [hae]; simp
  · intro h a
    obtain ⟨e,r,he,hr,ha,hd⟩ := h a
    have hae : a*e=0 := hd e a (mul_comm a e)
    refine ⟨e,he,fun x => ⟨?_,?_⟩⟩
    · intro hx
      have hax : a*(x-e*x)=0 := by
        calc
          a*(x-e*x)=a*x-(a*e)*x := by ring
          _=0 := by rw [hx,hae]; simp
      have hex : e*(x-e*x)=0 := by
        calc
          e*(x-e*x)=e*x-(e*e)*x := by ring
          _=0 := by rw [he]; simp
      have hrr : r*(x-e*x)=0 := by
        have hr' : r=a-e := by rw [ha]; ring
        rw [hr',sub_mul,hax,hex]
        simp
      exact sub_eq_zero.mp (hr _ hrr)
    · intro hx
      calc
        a*x=a*(e*x) := by rw [← hx]
        _=(a*e)*x := by ring
        _=0 := by rw [hae]; simp

theorem domainModel (R : Type*) [CommRing R] [IsDomain R] : Laws R := by
  apply (rickart_iff R).mp
  intro a
  by_cases ha : a=0
  · exact ⟨1,by simp,fun x => by simp [ha]⟩
  · refine ⟨0,by simp,?_⟩
    intro x
    simp [mul_eq_zero,ha]

def Clean (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ e u : R, e*e=e ∧ IsUnit u ∧ a=e+u

theorem integersNotClean : ¬ Clean ℤ := by
  intro h
  obtain ⟨e,u,he,hu,hs⟩ := h 3
  have hprod : e*(e-1)=0 := by nlinarith only [he]
  have e0 : e=0 ∨ e=1 := by
    rcases mul_eq_zero.mp hprod with h|h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hu' : u=1 ∨ u= -1 := Int.isUnit_iff.mp hu
  rcases e0 with h|h <;> rcases hu' with h'|h' <;> omega

theorem concreteModel : Laws ℤ ∧ ¬ Clean ℤ := ⟨domainModel ℤ,integersNotClean⟩
#print axioms rickart_iff
#print axioms domainModel
#print axioms integersNotClean
#print axioms concreteModel
end LeanMathProofs.Range0851_0900.N0858
