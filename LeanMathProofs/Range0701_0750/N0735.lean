import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Fintype.Basic
/-! Ehrenfeucht–Rozenberg, Reaction systems, Theoretical Computer Science
(2008), definition of reactions and result of a set of reactions, §2.
https://www.sciencedirect.com/science/article/pii/S0304397508007184/pdf#page=3
Finite background alphabet, nonempty reactants/inhibitors/products, disjoint
reactants and inhibitors. Set semantics models simultaneous enabling and
union of all products; no resource depletion or biological claims.
-/
namespace LeanMathProofs.Range0701_0750.N0735
structure Reaction (X : Type*) [DecidableEq X] where
  reactants : Finset X
  inhibitors : Finset X
  products : Finset X
  rNonempty : reactants.Nonempty
  iNonempty : inhibitors.Nonempty
  pNonempty : products.Nonempty
  separate : Disjoint reactants inhibitors

def enabled {X : Type*} [DecidableEq X] (r : Reaction X) (state : Finset X) : Prop :=
  r.reactants ⊆ state ∧ Disjoint r.inhibitors state

structure System (X : Type*) [DecidableEq X] [Fintype X] where
  rules : List (Reaction X)

def result {X : Type*} [DecidableEq X] [Fintype X] (S : System X)
    (state : Finset X) : Set X :=
  {x | ∃ r ∈ S.rules, enabled r state ∧ x ∈ r.products}

theorem safeExtension {X : Type*} [DecidableEq X] [Fintype X]
    (S : System X) (u v : Finset X) (h : u ⊆ v)
    (hSafe : ∀ r ∈ S.rules, enabled r u → Disjoint r.inhibitors v) :
    result S u ⊆ result S v := by
  intro x hx
  obtain ⟨r,hr,hen,hx⟩ := hx
  exact ⟨r,hr,⟨fun _ ha => h (hen.1 ha),hSafe r hr hen⟩,hx⟩

theorem incompatible {X : Type*} [DecidableEq X]
    (r s : Reaction X) (u : Finset X) (a : X)
    (hr : a ∈ r.reactants) (hs : a ∈ s.inhibitors) :
    ¬ (enabled r u ∧ enabled s u) := by
  rintro ⟨h1,h2⟩
  exact (Finset.disjoint_left.mp h2.2 hs) (h1.1 hr)

def rule : Reaction Bool where
  reactants := {true}
  inhibitors := {false}
  products := {true}
  rNonempty := by decide
  iNonempty := by decide
  pNonempty := by decide
  separate := by decide

def model : System Bool := ⟨[rule]⟩

theorem growthCanDisable :
    ({true} : Finset Bool) ⊆ {true,false} ∧
    true ∈ result model {true} ∧ true ∉ result model {true,false} := by
  refine ⟨by decide,⟨rule,by simp [model],by unfold enabled; decide,by decide⟩,?_⟩
  rintro ⟨r,hr,he,_⟩
  have e : r = rule := by simpa [model] using hr
  subst r
  exact (show ¬ enabled rule {true,false} by unfold enabled; decide) he
#print axioms safeExtension
#print axioms incompatible
#print axioms model
#print axioms growthCanDisable
end LeanMathProofs.Range0701_0750.N0735
