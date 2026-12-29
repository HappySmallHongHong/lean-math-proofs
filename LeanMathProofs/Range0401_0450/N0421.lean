import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Shafer, belief functions from finite basic probability assignments,
https://www.glennshafer.com/assets/downloads/articles/article48.pdf#page=1 .
The two-monotone property is derived, not assumed. -/
namespace LeanMathProofs.Range0401_0450.N0421
open Finset
open scoped BigOperators
structure Mass (X : Type) [DecidableEq X] [Fintype X] where
  inhabited : Nonempty X
  m : Finset X→ℝ
  nonneg : ∀ s, 0≤m s
  empty : m ∅=0
  total : ∑ s ∈ (univ : Finset X).powerset, m s=1
variable {X : Type} [DecidableEq X] [Fintype X] (M : Mass X)
noncomputable def bel (a : Finset X) : ℝ :=
  ∑ s ∈ (univ : Finset X).powerset, if s⊆a then M.m s else 0
theorem twoMonotone (a b : Finset X) : bel M a+bel M b≤bel M (a∪b)+bel M (a∩b) := by
  unfold bel
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases ha : s⊆a <;> by_cases hb : s⊆b
  · have hu : s⊆a∪b := ha.trans Finset.subset_union_left
    have hi : s⊆a∩b := Finset.subset_inter ha hb
    simp [ha,hb,hu,hi]
  · have hu : s⊆a∪b := ha.trans Finset.subset_union_left
    have hi : ¬ s⊆a∩b := fun h => hb (h.trans Finset.inter_subset_right)
    simp [ha,hb,hu,hi]
  · have hu : s⊆a∪b := hb.trans Finset.subset_union_right
    have hi : ¬ s⊆a∩b := fun h => ha (h.trans Finset.inter_subset_left)
    simp [ha,hb,hu,hi]
  · have hi : ¬ s⊆a∩b := fun h => ha (h.trans Finset.inter_subset_left)
    simp only [ha,hb,hi,ite_false,add_zero]
    split
    · exact M.nonneg s
    · exact le_refl _
noncomputable def model : Mass Bool where
  inhabited := ⟨true⟩
  m := fun s=> if s=univ then 1 else 0
  nonneg := by intro s; split <;> norm_num
  empty := by
    have h : (∅ : Finset Bool) ≠ univ := by decide
    simp only [if_neg h]
  total := by
    rw [Finset.sum_ite_eq']
    simp
#print axioms twoMonotone
#print axioms model
end LeanMathProofs.Range0401_0450.N0421
