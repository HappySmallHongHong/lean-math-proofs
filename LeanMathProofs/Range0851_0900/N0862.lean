import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-!
Neil Epstein and Jay Shapiro, *Rings where a non-nilpotent sum of units is a unit*,
Journal of Algebra (2025), arXiv:2307.11036, Definition 1.1 and Proposition 2.1(2),(3),(5).
https://arxiv.org/pdf/2307.11036
In a commutative ring every sum of two units is a unit or nilpotent.
We formalize the subring and finite-sum characterizations and concrete examples.
-/
namespace LeanMathProofs.Range0851_0900.N0862

def UnitAdditive (R : Type*) [CommRing R] : Prop :=
  ∀ u v : R, IsUnit u → IsUnit v → IsUnit (u+v) ∨ IsNilpotent (u+v)

def UN {R : Type*} [CommRing R] (r : R) : Prop := IsUnit r ∨ IsNilpotent r

theorem closed_add {R : Type*} [CommRing R] (h : UnitAdditive R)
    {a b : R} (ha : UN a) (hb : UN b) : UN (a+b) := by
  rcases ha with hu|hn <;> rcases hb with hv|hm
  · exact h a b hu hv
  · exact Or.inl (hm.isUnit_add_left_of_commute hu (Commute.all _ _))
  · exact Or.inl (hn.isUnit_add_right_of_commute hv (Commute.all _ _))
  · exact Or.inr ((Commute.all a b).isNilpotent_add hn hm)

theorem closed_mul {R : Type*} [CommRing R]
    {a b : R} (ha : UN a) (hb : UN b) : UN (a*b) := by
  rcases ha with hu|hn
  · rcases hb with hv|hm
    · exact Or.inl (hu.mul hv)
    · exact Or.inr ((Commute.all a b).isNilpotent_mul_right hm)
  · exact Or.inr ((Commute.all a b).isNilpotent_mul_left hn)

def unitsNilSubring {R : Type*} [CommRing R] (h : UnitAdditive R) : Subring R where
  carrier := {x | UN x}
  zero_mem' := Or.inr IsNilpotent.zero
  one_mem' := Or.inl isUnit_one
  add_mem' := closed_add h
  mul_mem' := closed_mul
  neg_mem' := by
    intro a ha
    rcases ha with hu|hn
    · exact Or.inl hu.neg
    · exact Or.inr hn.neg

theorem iff_subring {R : Type*} [CommRing R] :
    UnitAdditive R ↔ ∃ S : Subring R, ∀ x : R, x∈S ↔ UN x := by
  constructor
  · intro h
    exact ⟨unitsNilSubring h,fun _ => Iff.rfl⟩
  · rintro ⟨S,hS⟩ a b ha hb
    exact (hS (a+b)).mp (S.add_mem ((hS a).mpr (Or.inl ha)) ((hS b).mpr (Or.inl hb)))

theorem finite_sum {R : Type*} [CommRing R] (h : UnitAdditive R) (l : List R)
    (hl : ∀ a∈l, IsUnit a) : UN l.sum := by
  induction l with
  | nil => exact Or.inr IsNilpotent.zero
  | cons a l ih =>
    rw [List.sum_cons]
    exact closed_add h (Or.inl (hl a (by simp))) (ih (fun b hb => hl b (by simp [hb])))

theorem model_ZMod4 : UnitAdditive (ZMod 4) := by
  have hh : ∀ a : ZMod 4, UN a := by
    intro a
    fin_cases a
    · exact Or.inr IsNilpotent.zero
    · exact Or.inl isUnit_one
    · exact Or.inr ⟨2,by change (2:ZMod 4)^2=0; decide⟩
    · exact Or.inl ⟨⟨3,3,by decide,by decide⟩,rfl⟩
  intro a b _ _
  exact hh (a+b)

theorem model_nonreduced : (2 : ZMod 4)≠0 ∧ IsNilpotent (2:ZMod 4) := by
  exact ⟨by decide,⟨2,by decide⟩⟩
#print axioms closed_add
#print axioms closed_mul
#print axioms unitsNilSubring
#print axioms iff_subring
#print axioms finite_sum
#print axioms model_ZMod4
#print axioms model_nonreduced
end LeanMathProofs.Range0851_0900.N0862
