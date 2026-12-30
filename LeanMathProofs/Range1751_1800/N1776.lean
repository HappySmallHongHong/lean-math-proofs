import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Notation

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q6.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=3
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1776
open BigOperators

def adj (i j:Fin 8) : Prop := (i.val ^^^ j.val) ∈ [1,2,4]
instance (i j:Fin 8) : Decidable (adj i j) := by unfold adj; infer_instance
def cost (l:Fin 8→Fin 8) (i j:Fin 8) : ℕ := (l i).val + (l j).val+2
theorem three (l:Fin 8→Fin 8) (hi:Function.Injective l) (i a b c:Fin 8) (h8:(l i).val=7)
 (ha:adj i a) (hb:adj i b) (hc:adj i c) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
 (s:ℕ) (hs:∀ v w,adj v w→cost l v w≤s) : 11≤s := by
  by_contra! hn
  have A:=hs i a ha; have B:=hs i b hb; have C:=hs i c hc
  unfold cost at A B C; rw [h8] at A B C
  have d1:(l a).val≠(l b).val := fun e=>hab (hi (Fin.ext e))
  have d2:(l a).val≠(l c).val := fun e=>hac (hi (Fin.ext e))
  have d3:(l b).val≠(l c).val := fun e=>hbc (hi (Fin.ext e))
  omega
theorem lower (l:Fin 8→Fin 8) (h:Function.Bijective l) (s:ℕ) (hs:∀ i j,adj i j→cost l i j≤s) : 11≤s := by
  obtain ⟨i,hi⟩ := h.2 7
  have h8:(l i).val=7 := by rw [hi]; rfl
  fin_cases i
  · exact three l h.1 0 1 2 4 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 1 0 3 5 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 2 3 0 6 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 3 2 1 7 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 4 5 6 0 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 5 4 7 1 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 6 7 4 2 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
  · exact three l h.1 7 6 5 3 h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s hs
def witnessLabel : Fin 8→Fin 8 := ![0,4,5,3,7,1,2,6]
theorem witness : Function.Bijective witnessLabel ∧ (∀ i j,adj i j→cost witnessLabel i j≤11) := by
  constructor
  · constructor
    · change ∀ i j, witnessLabel i=witnessLabel j→i=j; decide
    · change ∀ j,∃ i,witnessLabel i=j; decide
  · decide
#print axioms three
#print axioms lower
#print axioms witness

end LeanMathProofs.Range1751_1800.N1776
