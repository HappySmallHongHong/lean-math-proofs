import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
/-! Federico Ardila, Semimatroids and their Tutte polynomials,
https://fardila.com/Articles/semimat.pdf §2 Definition 2.1.
The rank is totalized off the central sets; all rank axioms concern only central sets.
-/
namespace LeanMathProofs.Range0651_0700.N0684
variable {α : Type*} [DecidableEq α]
structure IsSemimatroid (C : Finset (Finset α)) (r : Finset α → ℕ) : Prop where
  nonempty : C.Nonempty
  down : ∀ X ∈ C, ∀ Y ⊆ X, Y ∈ C
  r1 : ∀ X ∈ C, r X ≤ X.card
  r2 : ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y → r X ≤ r Y
  r3 : ∀ X ∈ C, ∀ Y ∈ C, X ∪ Y ∈ C → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y
  cr1 : ∀ X ∈ C, ∀ Y ∈ C, r X = r (X ∩ Y) → X ∪ Y ∈ C
  cr2 : ∀ X ∈ C, ∀ Y ∈ C, r X < r Y → ∃ y ∈ Y, y ∉ X ∧ insert y X ∈ C

-- Strengthened central union rule CR1' in §2.
theorem central_union_rank {C : Finset (Finset α)} {r : Finset α → ℕ}
    (h : IsSemimatroid C r) {X Y : Finset α} (hx : X ∈ C) (hy : Y ∈ C)
    (he : r X = r (X ∩ Y)) : X ∪ Y ∈ C ∧ r (X ∪ Y) = r Y := by
  have hu := h.cr1 X hx Y hy he
  have hge := h.r2 Y hy (X ∪ Y) hu Finset.subset_union_right
  have hle := h.r3 X hx Y hy hu
  exact ⟨hu, by omega⟩

-- Local rank increments R2' in §2.
theorem rank_increment {C : Finset (Finset α)} {r : Finset α → ℕ}
    (h : IsSemimatroid C r) {X : Finset α} {x : α} (hi : insert x X ∈ C) :
    r (insert x X) = r X ∨ r (insert x X) = r X + 1 := by
  by_cases hx : x ∈ X
  · left
    rw [Finset.insert_eq_of_mem hx]
  · have hc := h.down (insert x X) hi X (Finset.subset_insert x X)
    have hs : ({x} : Finset α) ∈ C := h.down (insert x X) hi {x}
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hu : X ∪ {x} = insert x X := by ext y; simp [or_comm]
    have huc : X ∪ {x} ∈ C := hu.symm ▸ hi
    have hsub := h.r3 X hc {x} hs huc
    have hr := h.r1 {x} hs
    have hmon := h.r2 X hc (insert x X) hi (Finset.subset_insert x X)
    rw [hu] at hsub
    simp at hr
    omega

def central : Finset (Finset (Fin 2)) := {∅,{0},{1}}
set_option synthInstance.maxSize 4096 in
theorem model : IsSemimatroid central Finset.card where
  nonempty := by unfold central; decide
  down := by unfold central; decide
  r1 := by unfold central; decide
  r2 := by unfold central; decide
  r3 := by unfold central; decide
  cr1 := by unfold central; decide
  cr2 := by unfold central; decide
theorem not_all_central : ({0,1} : Finset (Fin 2)) ∉ central := by unfold central; decide

#print axioms central_union_rank
#print axioms rank_increment
#print axioms model
#print axioms not_all_central
end LeanMathProofs.Range0651_0700.N0684
