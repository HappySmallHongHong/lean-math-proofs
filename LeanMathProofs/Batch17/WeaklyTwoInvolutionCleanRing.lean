import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Hassan, On Weakly 2-Invo Clean Rings With Some Properties in Graph Theory,
DOI 10.1155/ijmm/3682352, Definition 1, section 2,
https://onlinelibrary.wiley.com/doi/10.1155/ijmm/3682352 .
Every element is the sum of two involutions and ±an idempotent.
We prove the domain-specific restriction to integer residues -3,...,3. -/
namespace Batch16.WeaklyTwoInvolutionCleanRing
def Laws (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ u v e : R, u*u=1 ∧ v*v=1 ∧ e*e=e ∧ (a=u+v+e ∨ a=u+v-e)
def TwoInvo (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ u v e : R, u*u=1 ∧ v*v=1 ∧ e*e=e ∧ a=u+v+e
private theorem invValues {R : Type*} [CommRing R] [IsDomain R] (u : R) (hu : u*u=1) :
    u=1 ∨ u= -1 := by
  have h : (u-1)*(u+1)=0 := by linear_combination hu
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
private theorem idemValues {R : Type*} [CommRing R] [IsDomain R] (e : R) (he : e*e=e) :
    e=0 ∨ e=1 := by
  have h : e*(e-1)=0 := by linear_combination he
  exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
theorem domain_elements {R : Type*} [CommRing R] [IsDomain R] (h : Laws R) (a : R) :
    a= -3 ∨ a= -2 ∨ a= -1 ∨ a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by
  obtain ⟨u,v,e,hu,hv,he,ha⟩ := h a
  rcases invValues u hu with rfl|rfl <;> rcases invValues v hv with rfl|rfl <;>
    rcases idemValues e he with rfl|rfl <;> rcases ha with rfl|rfl <;>
    norm_num
theorem concreteSeven : Laws (ZMod 7) := by
  intro a
  have h : ∃ n : ℕ, n<7 ∧ (n:ZMod 7)=a := ⟨a.val,ZMod.val_lt a,ZMod.natCast_zmod_val a⟩
  obtain ⟨n,hn,rfl⟩ := h
  interval_cases n
  · exact ⟨1,-1,0,by decide,by decide,by decide,Or.inl (by decide)⟩
  · exact ⟨1,-1,1,by decide,by decide,by decide,Or.inl (by decide)⟩
  · exact ⟨1,1,0,by decide,by decide,by decide,Or.inl (by decide)⟩
  · exact ⟨1,1,1,by decide,by decide,by decide,Or.inl (by decide)⟩
  · exact ⟨-1,-1,1,by decide,by decide,by decide,Or.inr (by decide)⟩
  · exact ⟨-1,-1,0,by decide,by decide,by decide,Or.inl (by decide)⟩
  · exact ⟨1,-1,1,by decide,by decide,by decide,Or.inr (by decide)⟩
theorem notEleven : ¬ Laws (ZMod 11) := by
  intro h
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have he := domain_elements h (4 : ZMod 11)
  exact (by decide +revert : ¬ ((4 : ZMod 11)= -3 ∨ (4 : ZMod 11)= -2 ∨ (4 : ZMod 11)= -1 ∨ (4 : ZMod 11)=0 ∨
    (4 : ZMod 11)=1 ∨ (4 : ZMod 11)=2 ∨ (4 : ZMod 11)=3)) he
#print axioms domain_elements
#print axioms concreteSeven
#print axioms notEleven
end Batch16.WeaklyTwoInvolutionCleanRing
