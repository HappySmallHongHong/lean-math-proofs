import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1553

-- Hoang, DML 18 (2026), Lemma 3.1 and Corollary 3.1, abstract underlying adjacency.
def clique {V : Type*} (R : V→V→Prop) (s : Finset V) : Prop :=
  ∀ x∈s,∀ y∈s,x≠y→R x y
theorem slideUnion {V : Type*} [DecidableEq V] (R : V→V→Prop) (symm : Symmetric R)
    (s : Finset V) (u v : V) (_hu:u∈s) (hv:v∉s) (he:R u v)
    (hs:clique R s) (ht:clique R (insert v (s.erase u))) :
    clique R (insert v s) ∧ (insert v s).card=s.card+1 := by
  constructor
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with hxv|hx
    · subst x
      rcases Finset.mem_insert.mp hy with hyv|hy
      · subst y; exact (hne rfl).elim
      · by_cases hyu : y=u
        · subst y;exact symm he
        · exact ht v (Finset.mem_insert_self _ _) y
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyu,hy⟩)) hne
    · rcases Finset.mem_insert.mp hy with hyv|hy
      · subst y
        by_cases hxu : x=u
        · subst x;exact he
        · exact ht x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu,hx⟩))
            v (Finset.mem_insert_self _ _) hne
      · exact hs x hx y hy hne
  · exact Finset.card_insert_of_not_mem hv
theorem maxCliqueIsolated {V : Type*} [DecidableEq V] (R : V→V→Prop) (symm : Symmetric R)
    (s : Finset V) (u v : V) (hu:u∈s) (hv:v∉s) (he:R u v)
    (hs:clique R s) (hmax:∀ t, clique R t → t.card≤s.card) :
    ¬clique R (insert v (s.erase u)) := by
  intro ht
  obtain ⟨ha,hb⟩:=slideUnion R symm s u v hu hv he hs ht
  have := hmax _ ha
  omega

#print axioms slideUnion
#print axioms maxCliqueIsolated

end LeanMathProofs.Range1551_1600.N1553
