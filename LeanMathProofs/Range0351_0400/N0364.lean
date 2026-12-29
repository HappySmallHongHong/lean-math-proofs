import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Frequency squares, definition from
https://www.math.md/files/qrs/v20-n1/v20-n1-%28pp37-52%29.pdf#page=1 .
Each symbol has its specified positive frequency in every row and column.
A global symbol count is obtained by summing all row counts.
-/
namespace LeanMathProofs.Range0351_0400.N0364
open Finset
structure FS (R S : Type) [Fintype R] [Fintype S] [DecidableEq S] where
  nonemptyR : Nonempty R
  nonemptyS : Nonempty S
  entry : R → R → S
  freq : S → Nat
  pos : ∀ s, 0 < freq s
  row : ∀ r s, (univ.filter (fun c => entry r c=s)).card=freq s
  col : ∀ c s, (univ.filter (fun r => entry r c=s)).card=freq s

variable {R S : Type} [Fintype R] [Fintype S] [DecidableEq S] (F : FS R S)
theorem totalFrequency (s : S) :
    (∑ r : R, ((univ : Finset R).filter (fun c => F.entry r c=s)).card) =
      Fintype.card R * F.freq s := by
  simp [F.row]

theorem rowColumnCoverage (r c : R) (s : S) :
    (∃ c',F.entry r c'=s) ∧ (∃ r',F.entry r' c=s) := by
  have hr := F.row r s
  have hc := F.col c s
  have hpr : 0 < ((univ : Finset R).filter (fun c => F.entry r c=s)).card := by
    rw [hr]; exact F.pos s
  have hpc : 0 < ((univ : Finset R).filter (fun r => F.entry r c=s)).card := by
    rw [hc]; exact F.pos s
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpr
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpc
  exact ⟨⟨x,(mem_filter.mp hx).2⟩,⟨y,(mem_filter.mp hy).2⟩⟩

def model : FS (Fin 4) Bool where
  nonemptyR := ⟨0⟩
  nonemptyS := ⟨false⟩
  entry := fun r c => decide ((r.val+c.val)%2=0)
  freq := fun _ => 2
  pos := by decide
  row := by decide
  col := by decide

#print axioms totalFrequency
#print axioms rowColumnCoverage
#print axioms model
end LeanMathProofs.Range0351_0400.N0364
