import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
/-! Victor Chepoi, Separation axiom S3 for geodesic convexity in graphs,
https://arxiv.org/pdf/2405.07512, §2 Definition 1, Theorem 2.
Finite convexity spaces: intersection closure and convex points; closure of
nonempty nested unions follows automatically on finite ground.
-/
namespace LeanMathProofs.Range0651_0700.N0694
variable {α : Type*} [DecidableEq α] [Fintype α]
structure IsConvexity (C : Finset (Finset α)) : Prop where
  empty : ∅ ∈ C
  whole : Finset.univ ∈ C
  single : ∀ x : α, {x} ∈ C
  inter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C

def Halfspace (C : Finset (Finset α)) (H : Finset α) :=
  H ∈ C ∧ Finset.univ \ H ∈ C
def S3 (C : Finset (Finset α)) :=
  ∀ A ∈ C, ∀ x : α, x ∉ A → ∃ H, Halfspace C H ∧ A ⊆ H ∧ x ∉ H
def Semispace (C : Finset (Finset α)) (x : α) (S : Finset α) :=
  S ∈ C ∧ x ∉ S ∧ ∀ B ∈ C, S ⊆ B → x ∉ B → B = S

-- Finite maximum extension of a convex set avoiding a point.
omit [Fintype α] in
theorem exists_semispace {C : Finset (Finset α)} {A : Finset α} {x : α}
    (ha : A ∈ C) (hx : x ∉ A) : ∃ S, Semispace C x S ∧ A ⊆ S := by
  classical
  let F := C.filter fun B => A ⊆ B ∧ x ∉ B
  have hF : F.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨ha,Finset.Subset.refl A,hx⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hS' := Finset.mem_filter.mp hS
  refine ⟨S,⟨hS'.1,hS'.2.2,?_⟩,hS'.2.1⟩
  intro B hB hSB hxB
  have hBF : B ∈ F := Finset.mem_filter.mpr ⟨hB,hS'.2.1.trans hSB,hxB⟩
  exact (Finset.eq_of_subset_of_card_le hSB (hmax B hBF)).symm

-- Theorem 2, first equivalence.
theorem s3_iff_semispaces (C : Finset (Finset α)) :
    S3 C ↔ ∀ x S, Semispace C x S → Halfspace C S := by
  constructor
  · intro h x S hs
    obtain ⟨H,hH,hSH,hxH⟩ := h S hs.1 x hs.2.1
    have e := hs.2.2 H hH.1 hSH hxH
    exact e ▸ hH
  · intro h A ha x hx
    obtain ⟨S,hS,hAS⟩ := exists_semispace ha hx
    exact ⟨S,h x S hS,hAS,hS.2.1⟩

-- Every convex set is the intersection of the halfspaces containing it.
theorem halfspace_separation_characterization (C : Finset (Finset α)) :
    S3 C ↔ ∀ A ∈ C, ∀ x : α, x ∈ A ↔
      ∀ H, Halfspace C H → A ⊆ H → x ∈ H := by
  classical
  constructor
  · intro h A ha x
    constructor
    · intro hx H _ hh
      exact hh hx
    · intro hx
      by_contra hn
      obtain ⟨H,hH,hAH,hxH⟩ := h A ha x hn
      exact hxH (hx H hH hAH)
  · intro h A ha x hx
    by_contra hn
    apply hx
    apply (h A ha x).2
    intro H hh hAH
    by_contra hxH
    exact hn ⟨H,hh,hAH,hxH⟩

def squareConvex : Finset (Finset (Fin 4)) :=
  {∅,{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,3},{0,1,2,3}}

set_option synthInstance.maxSize 4096 in
theorem square_model : IsConvexity squareConvex where
  empty := by unfold squareConvex; decide
  whole := by unfold squareConvex; decide
  single := by unfold squareConvex; decide
  inter := by unfold squareConvex; decide
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem square_s3 : S3 squareConvex := by unfold S3 Halfspace squareConvex; decide
theorem diagonal_not_convex : ({0,2} : Finset (Fin 4)) ∉ squareConvex := by unfold squareConvex; decide

#print axioms exists_semispace
#print axioms s3_iff_semispaces
#print axioms halfspace_separation_characterization
#print axioms square_model
#print axioms square_s3
#print axioms diagonal_not_convex
end LeanMathProofs.Range0651_0700.N0694
