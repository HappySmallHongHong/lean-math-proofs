import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
/-! Kreps (1979), preference for flexibility,
https://www.gsb.stanford.edu/faculty-research/publications/representation-theorem-preference-flexibility .
Complete transitive preferences on nonempty finite menus; larger menus
are weakly preferred, and redundant expansion remains redundant after
an arbitrary additional menu. Derive closure under union of redundancies.
-/
namespace LeanMathProofs.Range0401_0450.N0431
open Finset
def Menu (X : Type) := {s : Finset X // s.Nonempty}

def union {X : Type} [DecidableEq X] (a b : Menu X) : Menu X :=
  ⟨a.val∪b.val,a.property.mono Finset.subset_union_left⟩

structure Kreps (X : Type) [DecidableEq X] [Fintype X] where
  nonempty : Nonempty X
  le : Menu X→Menu X→Prop
  complete : ∀ a b, le a b ∨ le b a
  trans : ∀ a b c, le a b → le b c → le a c
  mono : ∀ a b, a.val⊆b.val → le a b
  extension : ∀ a b c, le (union a b) a → le (union (union a b) c) (union a c)

variable {X : Type} [DecidableEq X] [Fintype X] (P : Kreps X)
theorem redundantUnion (a b c : Menu X) (hb : P.le (union a b) a)
    (hc : P.le (union a c) a) : P.le (union a (union b c)) a := by
  have h := P.extension a b c hb
  have e : union a (union b c)=union (union a b) c := by
    apply Subtype.ext
    simp only [union]
    exact Finset.union_assoc .. |>.symm
  rw [e]
  exact P.trans _ _ _ h hc

theorem persistentIndifference (a b c : Menu X) (h : P.le (union a b) a) :
    P.le (union a c) (union (union a b) c) ∧
    P.le (union (union a b) c) (union a c) := by
  exact ⟨P.mono _ _ (Finset.union_subset_union_left Finset.subset_union_left),P.extension a b c h⟩

def model : Kreps Bool where
  nonempty := ⟨true⟩
  le := fun a b => true ∈ a.val → true ∈ b.val
  complete := by
    classical
    intro a b
    by_cases h : true∈a.val
    · exact Or.inr (fun _ => h)
    · exact Or.inl (fun ha => False.elim (h ha))
  trans := by intro a b c h k ha; exact k (h ha)
  mono := by intro a b h ha; exact h ha
  extension := by
    intro a b c h
    simp only [union,Finset.mem_union]
    intro hx
    rcases hx with hx|hx
    · exact Or.inl (h (Finset.mem_union.mpr hx))
    · exact Or.inr hx

#print axioms redundantUnion
#print axioms persistentIndifference
#print axioms model
end LeanMathProofs.Range0401_0450.N0431
