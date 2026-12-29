import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
/-!
G. Calugareanu and T. Y. Lam, *Fine rings: A new class of simple rings*,
J Algebra Appl 15 (2016), 1650173, DOI 10.1142/S0219498816501735.
https://www.math.ubbcluj.ro/~calu/fine.pdf
Definition p2, Theorem 2.3(1),(2),(3) and Theorem 2.8(1).
A fine ring is nonzero, and every nonzero element is a sum of a unit and
a nilpotent. We prove that an ideal containing a fine element is the whole
ring, hence simplicity, plus the two-unit decomposition away from one.
-/
namespace LeanMathProofs.Range0851_0900.N0892

def FineElem {R : Type*} [Ring R] (a : R) : Prop :=
  ∃ u n : R, IsUnit u ∧ IsNilpotent n ∧ a=u+n

def Fine (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a : R, a≠0 → FineElem a

theorem ideal_eq_top_of_fine {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] {a : R} (ha : a∈I) (hf : FineElem a) : I=⊤ := by
  by_contra hi
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hi
  obtain ⟨u,n,hu,hn,he⟩ := hf
  have hzero : Ideal.Quotient.mk I a=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [he,map_add] at hzero
  have hU : IsUnit (Ideal.Quotient.mk I u) := hu.map (Ideal.Quotient.mk I)
  have hN : IsNilpotent (Ideal.Quotient.mk I n) := hn.map (Ideal.Quotient.mk I)
  have hneg : Ideal.Quotient.mk I u = -(Ideal.Quotient.mk I n) := eq_neg_of_add_eq_zero_left hzero
  apply hU.not_isNilpotent
  rw [hneg]
  exact hN.neg

theorem simplicity {R : Type*} [Ring R] (h : Fine R)
    (I : Ideal R) [I.IsTwoSided] : I=⊥ ∨ I=⊤ := by
  classical
  by_cases hi : I=⊥
  · exact Or.inl hi
  · right
    have he : ∃ a : R, a∈I ∧ a≠0 := by
      by_contra! hfalse
      apply hi
      exact le_antisymm (fun a ha => (Ideal.mem_bot).mpr (hfalse a ha)) bot_le
    obtain ⟨a,ha,hne⟩ := he
    exact ideal_eq_top_of_fine I ha (h.2 a hne)

theorem fine_map {R S : Type*} [Ring R] [Ring S] [Nontrivial S]
    (f : R →+* S) {a : R} (h : FineElem a) : f a≠0 ∧ FineElem (f a) := by
  obtain ⟨u,n,hu,hn,hu_n⟩ := h
  have hU := hu.map f
  have hN := hn.map f
  have he : f a=f u+f n := by rw [hu_n,map_add]
  refine ⟨?_,⟨f u,f n,hU,hN,he⟩⟩
  intro hz
  have he' : f u= -(f n) := eq_neg_of_add_eq_zero_left (he.symm.trans hz)
  apply hU.not_isNilpotent
  rw [he']
  exact hN.neg

theorem two_unit {R : Type*} [Ring R] (h : Fine R) (a : R) (ha : a≠1) :
    ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a=u+v := by
  obtain ⟨u,n,hu,hn,he⟩ := h.2 (a-1) (sub_ne_zero.mpr ha)
  refine ⟨u,n+1,hu,hn.isUnit_add_one,?_⟩
  calc
    a=(a-1)+1 := (sub_add_cancel _ _).symm
    _=u+(n+1) := by rw [he,add_assoc]

theorem division_ring_model (R : Type*) [DivisionRing R] : Fine R := by
  refine ⟨inferInstance,?_⟩
  intro a ha
  exact ⟨a,0,isUnit_iff_ne_zero.mpr ha,IsNilpotent.zero,by simp⟩

theorem model : Fine ℚ := division_ring_model _
theorem not_model_ZMod4 : ¬ Fine (ZMod 4) := by
  intro h
  obtain ⟨u,n,hu,hn,he⟩ := h.2 2 (by decide)
  have hm : IsNilpotent (2 : ZMod 4) := ⟨2,by decide⟩
  have hu' : u=2-n := by rw [he]; ring
  have hnil : IsNilpotent u := by rw [hu']; exact (Commute.all _ _).isNilpotent_sub hm hn
  letI : Nontrivial (ZMod 4) := h.1
  exact hu.not_isNilpotent hnil

#print axioms ideal_eq_top_of_fine
#print axioms simplicity
#print axioms fine_map
#print axioms two_unit
#print axioms division_ring_model
#print axioms model
#print axioms not_model_ZMod4
end LeanMathProofs.Range0851_0900.N0892
