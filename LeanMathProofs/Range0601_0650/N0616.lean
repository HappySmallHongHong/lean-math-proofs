import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
/-! Tactical decomposition: partition points and blocks into classes,
and require each pair of classes to be a regular incidence submatrix.
Source: "Soft-Groups and Soft-Planes", Def 1.9,
https://thesis.unipd.it/retrieve/be4919c7-da47-40c7-aea4-067b0f5584ef/Soft-Groups_and_Soft-Planes.pdf#page=9
Here types P i and B j represent the disjoint classes, with finite nonempty fibers.
-/
namespace LeanMathProofs.Range0601_0650.N0616
open scoped BigOperators
structure TD (I J : Type*) (P : I → Type*) (B : J → Type*)
    [∀ i, Fintype (P i)] [∀ j, Fintype (B j)] where
  pNonempty : ∀ i, Nonempty (P i)
  bNonempty : ∀ j, Nonempty (B j)
  inc : ∀ i j, P i → B j → Bool
  row : I → J → Nat
  col : I → J → Nat
  rowUniform : ∀ i j p, ∑ b : B j, (if inc i j p b then 1 else 0) = row i j
  colUniform : ∀ i j b, ∑ p : P i, (if inc i j p b then 1 else 0) = col i j

theorem balance {I J : Type*} {P : I → Type*} {B : J → Type*}
    [∀ i, Fintype (P i)] [∀ j, Fintype (B j)] (T : TD I J P B)
    (i : I) (j : J) : Fintype.card (P i) * T.row i j = Fintype.card (B j) * T.col i j := by
  classical
  calc
    _ = ∑ p : P i, T.row i j := by simp
    _ = ∑ p : P i, ∑ b : B j, (if T.inc i j p b then 1 else 0) := by
      apply Finset.sum_congr rfl; intro p _; symm; exact T.rowUniform i j p
    _ = ∑ b : B j, ∑ p : P i, (if T.inc i j p b then 1 else 0) := Finset.sum_comm
    _ = ∑ b : B j, T.col i j := by
      apply Finset.sum_congr rfl; intro b _; exact T.colUniform i j b
    _ = _ := by simp

def model : TD Bool Bool (fun _ => Bool) (fun _ => Bool) where
  pNonempty := fun _ => ⟨false⟩
  bNonempty := fun _ => ⟨false⟩
  inc i j p b := if i == j then p == b else true
  row i j := if i == j then 1 else 2
  col i j := if i == j then 1 else 2
  rowUniform := by decide
  colUniform := by decide
#print axioms balance
#print axioms model
end LeanMathProofs.Range0601_0650.N0616
