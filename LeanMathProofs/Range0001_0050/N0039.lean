import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace LeanMathProofs.Range0001_0050.N0039
open Finset
open scoped BigOperators

-- The subsets are covered by the families missing at least one block.
theorem solution (m k : ℕ) :
    Nat.choose ((m+1)*k) m ≤ (m+1) * Nat.choose (m*k) m := by
  classical
  let A : Finset (Fin (m+1) × Fin k) := univ ×ˢ univ
  let B (i : Fin (m+1)) : Finset (Fin (m+1) × Fin k) :=
    (univ.erase i) ×ˢ univ
  have hA : A.card = (m+1)*k := by simp [A]
  have hB (i : Fin (m+1)) : (B i).card = m*k := by simp [B]
  have hcover : A.powersetCard m ⊆ univ.biUnion (fun i => (B i).powersetCard m) := by
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    have him : (S.image Prod.fst).card ≤ m := by
      exact card_image_le.trans (Nat.le_of_eq hc)
    have himlt : (S.image Prod.fst).card < (univ : Finset (Fin (m+1))).card := by
      simp; omega
    obtain ⟨i,_,hi⟩ := exists_mem_not_mem_of_card_lt_card himlt
    apply mem_biUnion.mpr
    refine ⟨i, mem_univ _, mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro x hx
    have hxi : x.1 ≠ i := by
      intro h
      apply hi
      exact mem_image.mpr ⟨x,hx,h⟩
    simp [B, hxi]
  calc
    Nat.choose ((m+1)*k) m = (A.powersetCard m).card := by rw [card_powersetCard,hA]
    _ ≤ (univ.biUnion (fun i => (B i).powersetCard m)).card := card_le_card hcover
    _ ≤ ∑ i : Fin (m+1), ((B i).powersetCard m).card := card_biUnion_le
    _ = (m+1)*Nat.choose (m*k) m := by simp [card_powersetCard,hB]

end LeanMathProofs.Range0001_0050.N0039
#print axioms LeanMathProofs.Range0001_0050.N0039.solution
