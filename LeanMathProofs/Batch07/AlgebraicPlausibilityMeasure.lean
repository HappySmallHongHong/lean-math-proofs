import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice
/-! Halpern and Hitchcock, Compact Representations of Extended Causal Models,
Definition 3.1, https://www.cs.cornell.edu/home/halpern/papers/compact.pdf#page=12 .
Powerset events with nonempty conditions; algebraic operations need satisfy
distributivity and cancellation only on admissible domains.
-/
namespace Batch07.AlgebraicPlausibilityMeasure
open Set
open scoped Classical
def domMul {X D : Type} (p : Set X → Set X → D) (a b : D) :=
  ∃ u v w : Set X, u ⊆ v ∧ v ⊆ w ∧ v.Nonempty ∧ a=p u v ∧ b=p v w
def domAdd {X D : Type} (p : Set X → Set X → D) (l : List D) :=
  ∃ v : Set X, ∃ l' : List (Set X), v.Nonempty ∧ l'.Pairwise Disjoint ∧ l=l'.map (fun a => p a v)

structure ACP (X D : Type) [PartialOrder D] [BoundedOrder D] where
  nonempty : Nonempty X
  p : Set X → Set X → D
  plus : D → D → D
  times : D → D → D
  bottom : ∀ v, v.Nonempty → p ∅ v=⊥
  top : ∀ v, v.Nonempty → p univ v=⊤
  monotone : ∀ a b v, v.Nonempty → a ⊆ b → p a v ≤ p b v
  restrict : ∀ a v, v.Nonempty → p a v=p (a∩v) v
  alg1 : ∀ a b v, v.Nonempty → Disjoint a b → p (a∪b) v=plus (p a v) (p b v)
  alg2 : ∀ u v w, u ⊆ v → v ⊆ w → v.Nonempty → p u w=times (p u v) (p v w)
  alg3 : ∀ a : D, ∀ l : List D, domAdd p l →
    domAdd p (l.map (times a)) → (∀ b ∈ l, domMul p a b) →
    domMul p a (l.foldr plus ⊥) →
    times a (l.foldr plus ⊥) = (l.map (times a)).foldr plus ⊥
  alg4 : ∀ a b c, domMul p a c → domMul p b c → c≠⊥ →
    times a c≤times b c → a≤b

variable {X D : Type} [PartialOrder D] [BoundedOrder D] (P : ACP X D)
theorem cancellation (u v b c : Set X) (hu : u⊆b) (hv : v⊆b)
    (hb : b⊆c) (hne : b.Nonempty) (hn : P.p b c ≠ ⊥)
    (h : P.p u c=P.p v c) : P.p u b=P.p v b := by
  have hdu : domMul P.p (P.p u b) (P.p b c) := ⟨u,b,c,hu,hb,hne,rfl,rfl⟩
  have hdv : domMul P.p (P.p v b) (P.p b c) := ⟨v,b,c,hv,hb,hne,rfl,rfl⟩
  rw [P.alg2 u b c hu hb hne,P.alg2 v b c hv hb hne] at h
  exact le_antisymm (P.alg4 _ _ _ hdu hdv hn h.le) (P.alg4 _ _ _ hdv hdu hn h.ge)

theorem boolDist (a : Bool) (l : List Bool) :
    (a && l.foldr Bool.or false) = (l.map (Bool.and a)).foldr Bool.or false := by
  induction l with
  | nil => cases a <;> rfl
  | cons b l ih =>
    simp only [List.foldr_cons,List.map_cons]
    cases a <;> cases b <;> simp_all

noncomputable def model : ACP Unit Bool where
  nonempty := ⟨()⟩
  p := fun a b => if ()∈a ∧ ()∈b then true else false
  plus := Bool.or
  times := Bool.and
  bottom := by intro v _; simp
  top := by
    intro v hv
    obtain ⟨x,hx⟩ := hv
    cases x
    simp [hx]
  monotone := by
    intro a b v hv h
    by_cases ha : ()∈a <;> by_cases hb : ()∈b <;> by_cases hcv : ()∈v <;> simp_all
    exact False.elim (hb (h ha))
  restrict := by
    intro a v hv
    by_cases ha : ()∈a <;> by_cases hb : ()∈v <;> simp [ha,hb]
  alg1 := by
    intro a b v hv hd
    by_cases ha : ()∈a <;> by_cases hb : ()∈b <;> by_cases hc : ()∈v <;> simp [ha,hb,hc]
  alg2 := by
    intro u v w huv hvw hv
    obtain ⟨x,hx⟩ := hv
    cases x
    have hw : ()∈w := hvw hx
    by_cases hu : ()∈u <;> simp [hu,hx,hw]
  alg3 := by intro a l _ _ _ _; exact boolDist a l
  alg4 := by
    intro a b c _ _ hc h
    cases c
    · exact False.elim (hc rfl)
    · simpa using h

#print axioms cancellation
#print axioms model
end Batch07.AlgebraicPlausibilityMeasure
