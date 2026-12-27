import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
/-! Huczynska–Jefferson–Nepšinská, Strong external difference families
in abelian and non-abelian groups, DOI 10.1007/s12095-021-00473-3,
Definition 2.1(ii). Additive abelian specialization. Ordered pairs retain
multiplicity. For disjoint equal-sized indexed subsets, all nonzero
external differences from each block occur λ times. We prove the exact
parameter identity and explicit 5,2,2,1 family. -/
open Finset BigOperators
namespace Batch18.StrongExternalDifferenceFamily
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable {I : Type*} [Fintype I] [DecidableEq I]
def external (A : I→Finset G) (i : I) : Finset (G×G) :=
    (A i) ×ˢ ((univ.erase i).biUnion A)
def diff (p : G×G) : G := p.1-p.2
def count (A : I→Finset G) (i : I) (g : G) := ((external A i).filter fun p=>diff p=g).card
structure Laws (A : I→Finset G) (k lam : ℕ) : Prop where
  blocks : 2≤Fintype.card I
  positive : 0<k
  card : ∀ i,(A i).card=k
  disj : ∀ i j, i≠j→Disjoint (A i) (A j)
  balanced : ∀ i g,g≠0→count A i g=lam

theorem parameter {A : I→Finset G} {k lam : ℕ} (H : Laws A k lam) (i : I) :
    k*((Fintype.card I-1)*k) = (Fintype.card G-1)*lam := by
  have hcard : ((univ.erase i).biUnion A).card=(Fintype.card I-1)*k := by
    rw [card_biUnion]
    · simp [H.card]
    · intro a ha b hb hab
      exact H.disj _ _ hab
  have hlo : (external A i).card=k*((Fintype.card I-1)*k) := by
    rw [external,card_product,H.card,hcard]
  have maps : ∀ p∈external A i, diff p∈univ.erase (0:G) := by
    intro p hp
    simp only [external,mem_product,mem_biUnion,mem_erase,mem_univ,true_and,diff] at hp ⊢
    obtain ⟨hp1,j,hji, hp2⟩:=hp
    refine ⟨?_,trivial⟩
    intro eq
    have peq:=sub_eq_zero.mp eq
    exact disjoint_left.mp (H.disj i j hji.1.symm) hp1 (peq.symm ▸ hp2)
  have Q:=card_eq_sum_card_fiberwise maps
  change (external A i).card=∑ g∈univ.erase (0:G),count A i g at Q
  have R : (∑ g∈univ.erase (0:G),count A i g) = (Fintype.card G-1)*lam := by
    rw [sum_congr rfl (fun g hg=>H.balanced i g (mem_erase.mp hg).1)]
    simp
  exact hlo.symm.trans (Q.trans R)

theorem cardinalBound {A : I→Finset G} {k lam : ℕ} (H : Laws A k lam) :
    Fintype.card I*k ≤ Fintype.card G := by
  have hc : (univ.biUnion A).card=Fintype.card I*k := by
    rw [card_biUnion]
    · simp [H.card]
    · intro a _ b _ hab
      exact H.disj a b hab
  rw [←hc]
  exact card_le_univ _

theorem admissible {A : I→Finset G} {k lam : ℕ} (H : Laws A k lam) :
    2≤Fintype.card I ∧ Fintype.card I*k ≤ Fintype.card G ∧
    lam*(Fintype.card G-1)=k^2*(Fintype.card I-1) := by
  have hi : 0<Fintype.card I := by have := H.blocks; omega
  obtain ⟨i⟩:= Fintype.card_pos_iff.mp hi
  refine ⟨H.blocks,cardinalBound H,?_⟩
  have Q:=parameter H i
  calc
    lam*(Fintype.card G-1)=(Fintype.card G-1)*lam:=Nat.mul_comm _ _
    _=k*((Fintype.card I-1)*k):=Q.symm
    _=k^2*(Fintype.card I-1):=by ring

def sample (i : Fin 2) : Finset (ZMod 5) := if i=0 then {0,1} else {2,4}
theorem model : Laws sample 2 1 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
#print axioms parameter
#print axioms cardinalBound
#print axioms admissible
#print axioms model
end Batch18.StrongExternalDifferenceFamily
