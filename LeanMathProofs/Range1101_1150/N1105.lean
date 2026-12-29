import Mathlib.Tactic
import Mathlib.Data.Finite.Card
import Mathlib.Algebra.Ring.Basic

/- Anderson and Nitin, A generalization of semiclean rings,
https://doi.org/10.1080/00927872.2019.1710177 .
Regular additive summand and periodic summand; commutative rings.
-/
namespace LeanMathProofs.Range1101_1150.N1105
variable {R : Type*} [CommRing R]
def Regular (a : R) : Prop := ∀ b : R, a*b=0 → b=0
def Periodic (a : R) : Prop := ∃ m n : ℕ, 0<m ∧ m<n ∧ a^m=a^n
def AlmostSemiclean : Prop := ∀ a : R, ∃ r p, Regular r ∧ Periodic p ∧ a=r+p
def Semiclean : Prop := ∀ a : R, ∃ r p, IsUnit r ∧ Periodic p ∧ a=r+p
theorem regular_unit [Finite R] (a : R) (h : Regular a) : IsUnit a := by
  have hi : Function.Injective (fun x : R => a*x) := by
    intro x y e
    have hz : a*(x-y)=0 := by rw [mul_sub]; exact sub_eq_zero.mpr e
    exact sub_eq_zero.mp (h _ hz)
  obtain ⟨b,hb⟩ := (Finite.injective_iff_surjective.mp hi) 1
  exact isUnit_of_mul_eq_one a b hb
theorem finite_equivalence [Finite R] : AlmostSemiclean (R:=R) ↔ Semiclean (R:=R) := by
  constructor
  · intro h a
    obtain ⟨r,p,hr,hp,ha⟩ := h a
    exact ⟨r,p,regular_unit _ hr,hp,ha⟩
  · intro h a
    obtain ⟨r,p,hr,hp,ha⟩ := h a
    refine ⟨r,p,?_,hp,ha⟩
    intro b hb
    exact hr.mul_right_cancel (by simpa [mul_comm] using hb)
theorem domain_model [IsDomain R] : AlmostSemiclean (R:=R) := by
  intro a
  by_cases h : a=0
  · refine ⟨-1,1,?_,⟨1,2,by decide,by decide,by simp⟩,by simp [h]⟩
    intro b hb
    simpa using hb
  · exact ⟨a,0,fun b hb => (mul_eq_zero.mp hb).resolve_left h,
      ⟨1,2,by decide,by decide,by simp⟩,by simp⟩
theorem integer_model : AlmostSemiclean (R:=ℤ) := domain_model
#print axioms finite_equivalence
#print axioms integer_model
end LeanMathProofs.Range1101_1150.N1105
