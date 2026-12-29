import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0463
open scoped BigOperators

abbrev Cell := Fin 5 × Fin 5
def color (p : Cell) : ℕ := (p.1.val+p.2.val)%3
def weight (p : Cell) : ℕ := if color p=0 then 1 else 0

def straight (t : Fin 3 → Cell) : Prop :=
  (∃ x y : ℕ, ∀ j, (t j).1.val=x+j.val ∧ (t j).2.val=y) ∨
  (∃ x y : ℕ, ∀ j, (t j).1.val=x ∧ (t j).2.val=y+j.val)

private theorem tile_weight (t : Fin 3 → Cell) (ht : straight t) :
    ∑ j, weight (t j)=1 := by
  have H : ∀ a b : Fin 5, (∑ j : Fin 3, (if (a.val+b.val+j.val)%3=0 then 1 else 0 : ℕ))=1 := by decide +kernel
  rcases ht with ⟨x,y,h⟩|⟨x,y,h⟩
  · have h0 := h 0
    have hx : x<5 := by have hh := (t 0).1.isLt; omega
    have hy : y<5 := by have hh := (t 0).2.isLt; omega
    calc
      (∑ j, weight (t j)) = ∑ j : Fin 3, (if (x+y+j.val)%3=0 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [weight,color,(h j).1,(h j).2]
        rw [Nat.add_right_comm]
      _ = 1 := H ⟨x,hx⟩ ⟨y,hy⟩
  · have h0 := h 0
    have hx : x<5 := by have hh := (t 0).1.isLt; omega
    have hy : y<5 := by have hh := (t 0).2.isLt; omega
    calc
      (∑ j, weight (t j)) = ∑ j : Fin 3, (if (x+y+j.val)%3=0 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [weight,color,(h j).1,(h j).2,Nat.add_assoc]
      _ = 1 := H ⟨x,hx⟩ ⟨y,hy⟩

set_option maxHeartbeats 1000000 in
/-- An exact cover by eight unit-width straight trominoes is impossible. -/
theorem no_cover (tiles : Fin 8 → Fin 3 → Cell)
    (ht : ∀ i, straight (tiles i))
    (hcover : ∀ p : Cell, (∑ i, ∑ j, if tiles i j=p then 1 else 0 : ℕ)
      = if p=((0:Fin 5),(0:Fin 5)) then 0 else 1) : False := by
  have hL : (∑ i : Fin 8, ∑ j : Fin 3, weight (tiles i j))=8 := by
    simp_rw [tile_weight _ (ht _)]
    simp
  have hR : (∑ p : Cell, weight p * (if p=((0:Fin 5),(0:Fin 5)) then 0 else 1))=7 := by decide +kernel
  have he : (∑ i : Fin 8, ∑ j : Fin 3, weight (tiles i j)) =
      ∑ p : Cell, weight p * (∑ i : Fin 8, ∑ j : Fin 3, if tiles i j=p then 1 else 0) := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 3, weight (tiles i j)) =
          ∑ i : Fin 8, ∑ j : Fin 3, ∑ p : Cell, weight p * (if tiles i j=p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp [mul_ite]
      _ = ∑ i : Fin 8, ∑ p : Cell, ∑ j : Fin 3, weight p * (if tiles i j=p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ p : Cell, ∑ i : Fin 8, ∑ j : Fin 3, weight p * (if tiles i j=p then 1 else 0) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  simp_rw [hcover] at he
  omega

#print axioms no_cover
end LeanMathProofs.Range0451_0500.N0463
