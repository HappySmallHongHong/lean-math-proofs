import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, General Round Q3.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/gen/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/gen/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1714

-- Each label chooses independently a permutation of the three columns by row.
abbrev Layout := Fin 4 → Equiv.Perm (Fin 3)
def containsLabel (f : Layout) (i j : Fin 3) (label : Fin 4) : Prop := f label i=j
theorem row_column (f : Layout) (i j : Fin 3) (k : Fin 4) :
    (∃! c, containsLabel f i c k) ∧ (∃! r, containsLabel f r j k) := by
  constructor
  · exact ⟨f k i,rfl,fun y h => h.symm⟩
  · refine ⟨(f k).symm j, (f k).apply_symm_apply j, ?_⟩
    intro y hy
    exact (f k).injective (hy.trans ((f k).apply_symm_apply j).symm)
-- Conversely every actual grid of label-membership predicates with one occurrence per row/column
-- determines a unique permutation independently for each label.
noncomputable def fromGrid (C : Fin 3 → Fin 3 → Fin 4 → Prop)
    (hr : ∀ i k, ∃! j, C i j k) (hc : ∀ j k, ∃! i, C i j k) : Layout := fun k =>
  Equiv.ofBijective (fun i=>Classical.choose (hr i k)) (by
    constructor
    · intro i j h
      have hi := (Classical.choose_spec (hr i k)).1
      have hj := (Classical.choose_spec (hr j k)).1
      change Classical.choose (hr i k)=Classical.choose (hr j k) at h
      change C i (Classical.choose (hr i k)) k at hi
      change C j (Classical.choose (hr j k)) k at hj
      rw [h] at hi
      exact (ExistsUnique.unique (hc (Classical.choose (hr j k)) k) hi hj)
    · intro j
      rcases hc j k with ⟨i,hi,_⟩
      exact ⟨i, (ExistsUnique.unique (hr i k) (Classical.choose_spec (hr i k)).1 hi)⟩)
theorem grid_recovers (C : Fin 3 → Fin 3 → Fin 4 → Prop)
    (hr : ∀ i k, ∃! j, C i j k) (hc : ∀ j k, ∃! i, C i j k) (i j : Fin 3) (k : Fin 4) :
    containsLabel (fromGrid C hr hc) i j k ↔ C i j k := by
  change Classical.choose (hr i k)=j ↔ C i j k
  constructor
  · intro h
    rw [←h]
    exact (Classical.choose_spec (hr i k)).1
  · intro h
    exact ExistsUnique.unique (hr i k) (Classical.choose_spec (hr i k)).1 h
#print axioms grid_recovers
theorem arrangements : Fintype.card Layout = 1296 := by
  rw [Fintype.card_fun, Fintype.card_perm]
  norm_num
#print axioms row_column
#print axioms arrangements

end LeanMathProofs.Range1701_1750.N1714
