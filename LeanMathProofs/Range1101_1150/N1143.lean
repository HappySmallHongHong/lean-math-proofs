import Mathlib.Tactic
import Mathlib.Topology.Separation.Basic
/- Levine generalized closed sets (1970), DOI 10.1007/BF02843888; see https://www.mdpi.com/2073-8994/16/5/527 §2.
-/
namespace LeanMathProofs.Range1101_1150.N1143
variable {X : Type*} [TopologicalSpace X]
def GClosed (A : Set X) : Prop := ∀ U : Set X, IsOpen U → A ⊆ U → closure A ⊆ U
theorem closed_imp {A : Set X} (h : IsClosed A) : GClosed A := by
  intro U _ hAU
  rwa [h.closure_eq]
theorem union {A B : Set X} (hA : GClosed A) (hB : GClosed B) : GClosed (A∪B) := by
  intro U hu hab
  rw [closure_union]
  exact Set.union_subset (hA U hu (Set.subset_union_left.trans hab))
    (hB U hu (Set.subset_union_right.trans hab))
theorem t1_equivalence [T1Space X] (A : Set X) : GClosed A ↔ IsClosed A := by
  refine ⟨fun h => ?_,closed_imp⟩
  rw [←closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro x hx
  by_contra hxa
  have hu : IsOpen ({x} : Set X)ᶜ := isClosed_singleton.isOpen_compl
  have hs : A ⊆ ({x} : Set X)ᶜ := by
    intro y hy hyx
    exact hxa (by simpa [Set.mem_singleton_iff.mp hyx] using hy)
  exact (h _ hu hs hx) (by simp)
theorem indiscrete_counterexample : letI : TopologicalSpace Bool := ⊤
    GClosed ({true} : Set Bool) ∧ ¬ IsClosed ({true} : Set Bool) := by
  letI : TopologicalSpace Bool := ⊤
  constructor
  · intro U hu hsub
    rcases (TopologicalSpace.isOpen_top_iff U).mp hu with h|h
    · have := hsub (Set.mem_singleton true)
      simp [h] at this
    · rw [h]; exact Set.subset_univ _
  · intro hc
    have ho := hc.isOpen_compl
    rcases (TopologicalSpace.isOpen_top_iff ({true} : Set Bool)ᶜ).mp ho with h|h
    · have : false ∈ ({true} : Set Bool)ᶜ := by simp
      simp [h] at this
    · have : true ∈ ({true} : Set Bool)ᶜ := by rw [h]; simp
      simp at this
#print axioms indiscrete_counterexample
#print axioms union
#print axioms t1_equivalence
end LeanMathProofs.Range1101_1150.N1143
