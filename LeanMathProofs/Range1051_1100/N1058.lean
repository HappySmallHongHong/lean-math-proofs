import Mathlib.Tactic
/-! Divisible difference sets in an additive abelian group, relative to a
subgroup; ordered pair multiplicities. Source: A nonexistence result on
difference sets, partial difference sets and divisible difference sets (2001),
https://doi.org/10.1016/S0378-3758(00)00278-0.
Also Davis, Almost Difference Sets and Reversible Divisible Difference Sets:
https://scholarship.richmond.edu/mathcs-faculty-publications/150/.
Relative subgroup encoded by a finite subset closed under subtraction and
containing the identity. -/
namespace LeanMathProofs.Range1051_1100.N1058
open Finset BigOperators
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
def pairs (D:Finset G) := (D×ˢD).filter fun p=>p.1≠p.2
def diff (p:G×G) := p.1-p.2
def count (D:Finset G) (g:G) := ((pairs D).filter fun p=>diff p=g).card
structure Laws (D N:Finset G) (l1 l2:ℕ) : Prop where
  origin : 0∈N
  closed : ∀ x∈N,∀ y∈N,x-y∈N
  balance : ∀ g:G,g≠0 → count D g=if g∈N then l1 else l2
omit [Fintype G] [AddCommGroup G] in
theorem countPairs (D:Finset G) : (pairs D).card=D.card*(D.card-1) := by
  have E : pairs D = D.biUnion fun x => {x} ×ˢ (D.erase x) := by
    ext p
    simp only [pairs,mem_filter,mem_product,mem_biUnion,mem_singleton,mem_erase]
    constructor
    · rintro ⟨⟨h1,h2⟩,hne⟩
      exact ⟨p.1,h1,rfl,hne.symm,h2⟩
    · rintro ⟨x,hx,he,hne,h2⟩
      subst x
      exact ⟨⟨hx,h2⟩,hne.symm⟩
  rw [E,card_biUnion]
  · simp only [card_product,card_singleton,one_mul]
    rw [sum_congr rfl (fun x hx=>card_erase_of_mem hx)]
    simp
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro p hp hq
    simp only [mem_product,mem_singleton] at hp hq
    exact ne (hp.1.symm.trans hq.1)
theorem weighted_count {D N:Finset G} {l1 l2:ℕ} (H:Laws D N l1 l2) :
    D.card*(D.card-1) = (∑ g∈univ.erase (0:G), if g∈N then l1 else l2) := by
  have M:∀ p∈pairs D,diff p∈univ.erase (0:G):=by
    intro p hp
    have hp':p.1≠p.2:=(mem_filter.mp hp).2
    exact mem_erase.mpr ⟨fun e=>hp' (sub_eq_zero.mp e),mem_univ _⟩
  have Q:=card_eq_sum_card_fiberwise M
  change (pairs D).card=∑ g∈univ.erase (0:G),count D g at Q
  rw [countPairs] at Q
  rw [Q]
  exact sum_congr rfl (fun g hg=>H.balance g (mem_erase.mp hg).1)
theorem parameter {D N:Finset G} {l1 l2:ℕ} (H:Laws D N l1 l2) :
    D.card*(D.card-1) = (N.card-1)*l1+(Fintype.card G-N.card)*l2 := by
  let A:=univ.erase (0:G)
  have E1:A.filter (fun g=>g∈N)=N.erase 0:=by ext x;simp [A,and_comm]
  have E2:A.filter (fun g=>g∉N)=univ\N:=by
    ext x
    simp [A]
    intro hx e
    exact hx (e ▸ H.origin)
  rw [weighted_count H]
  change (∑ g∈A,if g∈N then l1 else l2)=_
  rw [sum_ite]
  simp only [sum_const,smul_eq_mul]
  rw [E1,E2,card_erase_of_mem H.origin,card_sdiff (subset_univ N),card_univ]
def sampleD : Finset (ZMod 6) := {0,1,3,4}
def sampleN : Finset (ZMod 6) := {0,3}
theorem model : Laws sampleD sampleN 4 2 := by
  constructor
  · decide
  · decide
  · decide
#print axioms countPairs
#print axioms weighted_count
#print axioms parameter
#print axioms model
end LeanMathProofs.Range1051_1100.N1058
