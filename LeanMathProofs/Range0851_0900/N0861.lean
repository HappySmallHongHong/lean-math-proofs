import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-!
Grigore Calugareanu, *UU rings*, Carpathian J. Math. 31 (2015), 157–163,
Definition 2.1, Remark 2.1(3), Proposition 2.4.
https://math.ubbcluj.ro/~calu/UU-cjm.pdf
A ring is UU if every unit minus 1 is nilpotent. The source assumes
a nonzero identity; the statements below also hold in the zero ring.
-/
namespace LeanMathProofs.Range0851_0900.N0861

def UU (R : Type*) [Ring R] : Prop :=
  ∀ u : R, IsUnit u → IsNilpotent (u-1)

def Clean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ e u : R, e*e=e ∧ IsUnit u ∧ a=e+u

def NilClean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ e n : R, e*e=e ∧ IsNilpotent n ∧ a=e+n

theorem unit_iff_nilpotent_sub_one {R : Type*} [Ring R] (h : UU R) (u : R) :
    IsUnit u ↔ IsNilpotent (u-1) := by
  constructor
  · exact h u
  · intro hnil
    have hu := hnil.isUnit_add_one
    rwa [sub_add_cancel] at hu

theorem two_nilpotent {R : Type*} [Ring R] (h : UU R) : IsNilpotent (2:R) := by
  have hn := (h (-1) isUnit_one.neg).neg
  have he : -((-1:R)-1)=2 := by norm_num
  rwa [he] at hn

theorem nilClean_implies_clean {R : Type*} [Ring R] (h : NilClean R) : Clean R := by
  intro a
  obtain ⟨e,n,he,hn,ha⟩ := h (a-1)
  refine ⟨e,n+1,he,hn.isUnit_add_one,?_⟩
  calc
    a = (a-1)+1 := by rw [sub_add_cancel]
    _ = e+(n+1) := by rw [ha,add_assoc]

theorem clean_iff_nilClean {R : Type*} [Ring R] (h : UU R) :
    Clean R ↔ NilClean R := by
  constructor
  · intro hc a
    obtain ⟨e,u,he,hu,ha⟩ := hc (a+1)
    refine ⟨e,u-1,he,h u hu,?_⟩
    calc
      a = (a+1)-1 := by rw [add_sub_cancel_right]
      _ = e+(u-1) := by rw [ha,add_sub_assoc]
  · exact nilClean_implies_clean

theorem model : UU (ZMod 4) := by
  letI : Fact (1<4) := ⟨by decide⟩
  intro u hu
  fin_cases u
  · have h0 : IsUnit (0:ZMod 4) := hu
    exact False.elim (not_isUnit_zero h0)
  · refine ⟨1,?_⟩
    change ((1:ZMod 4)-1)^1=0
    decide
  · have h2 : IsUnit (2:ZMod 4) := hu
    exact False.elim ((show IsNilpotent (2:ZMod 4) from ⟨2,by decide⟩).not_isUnit h2)
  · exact ⟨2,by change ((3:ZMod 4)-1)^2=0; decide⟩

theorem model_two_nonzero : (2 : ZMod 4) ≠ 0 := by decide

theorem not_model_ZMod3 : ¬ UU (ZMod 3) := by
  intro h
  have hu : IsUnit (2:ZMod 3) := ⟨⟨2,2,by decide,by decide⟩,rfl⟩
  have hn := h 2 hu
  have he : (2 : ZMod 3)-1=1 := by decide
  rw [he] at hn
  exact isUnit_one.not_isNilpotent hn
#print axioms unit_iff_nilpotent_sub_one
#print axioms two_nilpotent
#print axioms nilClean_implies_clean
#print axioms clean_iff_nilClean
#print axioms model
#print axioms model_two_nonzero
#print axioms not_model_ZMod3
end LeanMathProofs.Range0851_0900.N0861
