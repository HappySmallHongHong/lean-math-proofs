import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
/-! Gnilke, Greferath and Pavčević, Mosaics of combinatorial designs,
DCC 86 (2018), 85–95, https://doi.org/10.1007/s10623-017-0328-6.
A multicolored incidence matrix whose color classes are t-designs.
The source constructs equal-parameter mosaics from resolvable designs;
here the parallel-class blocks are indexed by an additive finite group.
-/
namespace LeanMathProofs.Range0851_0900.N0900
open Finset
variable {P B C : Type*} [Fintype P] [Fintype B] [DecidableEq C]
def blockPoints (M : P→B→C) (b : B) (c : C) :=
  univ.filter fun p => M p b=c
def commonBlocks (M : P→B→C) (S : Finset P) (c : C) :=
  univ.filter fun b => ∀ p∈S, M p b=c

structure IsMosaic (M : P→B→C) (t k lam : C→ℕ) : Prop where
  nonemptyP : Nonempty P
  nonemptyB : Nonempty B
  nonemptyC : Nonempty C
  parameter : ∀ c, 0<t c ∧ t c≤k c ∧ k c≤Fintype.card P ∧ 0<lam c
  block_size : ∀ b c, (blockPoints M b c).card=k c
  design : ∀ S : Finset P, ∀ c, S.card=t c → (commonBlocks M S c).card=lam c

section Resolvable
variable {R : Type*} [Fintype R] [Fintype C] [AddCommGroup C]
def origPoints (f : P→R→C) (rc : R×C) :=
  univ.filter fun p => f p rc.1=rc.2
def origBlocks (f : P→R→C) (S : Finset P) :=
  univ.filter fun rc : R×C => ∀ p∈S, f p rc.1=rc.2

structure IsResolvable (f : P→R→C) (t k lam : ℕ) : Prop where
  nonemptyP : Nonempty P
  nonemptyR : Nonempty R
  parameter : 0<t ∧ t≤k ∧ k≤Fintype.card P ∧ 0<lam
  block_size : ∀ rc, (origPoints f rc).card=k
  design : ∀ S : Finset P, S.card=t → (origBlocks f S).card=lam

def mosaic (f : P→R→C) (p : P) (rc : R×C) := f p rc.1-rc.2

theorem construct {f : P→R→C} {t k lam : ℕ} (h : IsResolvable f t k lam) :
    IsMosaic (mosaic f) (fun _=>t) (fun _=>k) (fun _=>lam) := by
  classical
  obtain ⟨hP,hR,hpar,hsize,hdesign⟩ := h
  refine ⟨hP,⟨Classical.choice hR,0⟩,⟨0⟩,fun _=>hpar,?_,?_⟩
  · intro rc c
    have he : blockPoints (mosaic f) rc c=origPoints f (rc.1,rc.2+c) := by
      ext p
      simp only [blockPoints,mosaic,origPoints,mem_filter,mem_univ,true_and]
      rw [sub_eq_iff_eq_add,add_comm]
    rw [he,hsize]
  · intro S c hS
    rw [← hdesign S hS]
    symm
    apply Finset.card_bij (fun rc _ => (rc.1,rc.2-c))
    · intro rc hrc
      simp only [origBlocks,commonBlocks,mosaic,mem_filter,mem_univ,true_and] at hrc ⊢
      intro p hp
      rw [hrc p hp]
      exact sub_sub_cancel _ _
    · intro rc _ rd _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact Prod.ext h1 (sub_left_inj.mp h2)
    · intro rc hrc
      simp only [origBlocks,commonBlocks,mosaic,mem_filter,mem_univ,true_and] at hrc ⊢
      refine ⟨(rc.1,rc.2+c),?_,?_⟩
      · simp only [origBlocks,mem_filter,mem_univ,true_and]
        intro p hp
        have he := sub_eq_iff_eq_add.mp (hrc p hp)
        simpa [add_comm] using he
      · congr 1
        exact add_sub_cancel_right rc.2 c

end Resolvable

-- Affine plane of order 2: three parallel classes, two 2-point blocks
-- per class. Coordinates are the two binary digits of a Fin 4 point.
def label (p : Fin 4) (r : Fin 3) : ZMod 2 :=
  if r=0 then (p.val/2 : ℕ) else if r=1 then (p.val%2 : ℕ)
  else (p.val/2+p.val%2 : ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
theorem affine_model : IsResolvable label 2 2 1 where
  nonemptyP := ⟨0⟩
  nonemptyR := ⟨0⟩
  parameter := by decide
  block_size := by unfold origPoints label; decide
  design := by unfold origBlocks label; decide

theorem model : IsMosaic (mosaic label) (fun _=>2) (fun _=>2) (fun _=>1) :=
  construct affine_model
#print axioms construct
#print axioms affine_model
#print axioms model
end LeanMathProofs.Range0851_0900.N0900
