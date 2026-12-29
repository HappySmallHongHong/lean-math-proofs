import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0801
/-- Ashrafi, Sheibani, Chen, "Rings involving idempotents, units and nilpotent
elements", https://arxiv.org/abs/1411.0119. -/
def WeaklyPrecious (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ e u n : R, e*e=e ∧ IsUnit u ∧ IsNilpotent n ∧
    (a=e+u+n ∨ a= -e+u+n)
def WeaklyClean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ e u : R, e*e=e ∧ IsUnit u ∧ (a=e+u ∨ a= -e+u)
variable {R S : Type*} [Ring R] [Ring S]
theorem from_weakly_clean (h : WeaklyClean R) : WeaklyPrecious R := by
  intro a
  obtain ⟨e,u,he,hu,ha⟩ := h a
  exact ⟨e,u,0,he,hu,IsNilpotent.zero,by simpa using ha⟩
theorem map_surjective (h : WeaklyPrecious R) (f : R→+* S) (hf : Function.Surjective f) :
    WeaklyPrecious S := by
  intro b
  obtain ⟨a,rfl⟩ := hf b
  obtain ⟨e,u,n,he,hu,hn,ha⟩ := h a
  refine ⟨f e,f u,f n,?_,f.isUnit_map hu,hn.map f,?_⟩
  · rw [←map_mul,he]
  · rcases ha with ha|ha
    · left; rw [ha,map_add,map_add]
    · right; rw [ha,map_add,map_add,map_neg]
theorem commutative_iff (A : Type*) [CommRing A] :
    WeaklyPrecious A ↔ WeaklyClean A := by
  constructor
  · intro h a
    obtain ⟨e,u,n,he,hu,hn,ha⟩ := h a
    have hv : IsUnit (u+n) := by simpa [add_comm] using hn.isUnit_add_right_of_commute hu (Commute.all _ _)
    refine ⟨e,u+n,he,hv,?_⟩
    rcases ha with ha|ha
    · left; rw [ha,add_assoc]
    · right; rw [ha,add_assoc]
  · exact from_weakly_clean
theorem reduced_iff [IsReduced R] : WeaklyPrecious R ↔ WeaklyClean R := by
  constructor
  · intro h a
    obtain ⟨e,u,n,he,hu,hn,ha⟩ := h a
    have hn0 := hn.eq_zero
    subst n
    exact ⟨e,u,he,hu,by simpa using ha⟩
  · exact from_weakly_clean
lemma unit_three : IsUnit (3:ZMod 4) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨3,by decide⟩
theorem model : WeaklyPrecious (ZMod 4) := by
  apply from_weakly_clean
  intro a
  fin_cases a
  · exact ⟨1,3,by simp,unit_three,Or.inl (by change (0:ZMod 4)=1+3; decide)⟩
  · exact ⟨0,1,by simp,isUnit_one,Or.inl (by change (1:ZMod 4)=0+1; decide)⟩
  · exact ⟨1,1,by simp,isUnit_one,Or.inl (by change (2:ZMod 4)=1+1; decide)⟩
  · exact ⟨0,3,by simp,unit_three,Or.inl (by change (3:ZMod 4)=0+3; decide)⟩
/-- The model is not reduced and supports a decomposition with nonzero idempotent,
unit and nilpotent. -/
theorem model_nontrivial : (2:ZMod 4)≠0 ∧ IsNilpotent (2:ZMod 4) ∧
    (1:ZMod 4)*1=1 ∧ IsUnit (1:ZMod 4) ∧ (0:ZMod 4)=1+1+2 :=
  ⟨by decide,⟨2,by decide⟩,by decide,isUnit_one,by decide⟩
#print axioms from_weakly_clean
#print axioms map_surjective
#print axioms commutative_iff
#print axioms reduced_iff
#print axioms model
#print axioms model_nontrivial
end LeanMathProofs.Range0801_0850.N0801
