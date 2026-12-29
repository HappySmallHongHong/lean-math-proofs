import Mathlib.Tactic
/-! CMS COMC 2021 C2, official solutions pp.8–10.
https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=9
Real entries in [-1,1], each adjacent 2x2 block has sum 0. -/
namespace LeanMathProofs.Range0901_0950.N0930
open scoped BigOperators
open Finset
def blocks {n : ℕ} (a : ℕ → ℕ → ℝ) : Prop :=
    ∀ i j, i+1<n → j+1<n → a i j + a (i+1) j + a i (j+1) + a (i+1) (j+1)=0
def total (n : ℕ) (a : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ j ∈ range n,a i j
theorem part_a (a : ℕ → ℕ → ℝ) (h : blocks (n:=6) a) : total 6 a=0 := by
  have h₁ := h 0 0 (by decide) (by decide)
  have h₂ := h 0 2 (by decide) (by decide)
  have h₃ := h 0 4 (by decide) (by decide)
  have h₄ := h 2 0 (by decide) (by decide)
  have h₅ := h 2 2 (by decide) (by decide)
  have h₆ := h 2 4 (by decide) (by decide)
  have h₇ := h 4 0 (by decide) (by decide)
  have h₈ := h 4 2 (by decide) (by decide)
  have h₉ := h 4 4 (by decide) (by decide)
  norm_num [total,Finset.sum_range_succ] at *
  linarith
theorem part_b (a : ℕ → ℕ → ℝ) (h : blocks (n:=3) a) :
    total 3 a + a 1 1 = a 0 0+a 2 2 ∧ total 3 a+a 1 1 = a 0 2+a 2 0 := by
  have h₁ := h 0 0 (by decide) (by decide)
  have h₂ := h 0 1 (by decide) (by decide)
  have h₃ := h 1 0 (by decide) (by decide)
  have h₄ := h 1 1 (by decide) (by decide)
  norm_num [total,Finset.sum_range_succ] at *
  constructor <;> linarith
theorem diag (a : ℕ → ℕ → ℝ) (h : blocks (n:=7) a) :
    total 7 a = a 0 0-a 1 1+a 2 2-a 3 3+a 4 4-a 5 5+a 6 6 := by
  have hh (i j : ℕ) (hi : i<6) (hj : j<6) := h i j (by omega) (by omega)
  -- Express the difference as a linear combination of adjacent block sums.
  unfold total
  norm_num [Finset.sum_range_succ]
  have h00 := hh 0 0 (by decide) (by decide)
  have h01 := hh 0 1 (by decide) (by decide)
  have h02 := hh 0 2 (by decide) (by decide)
  have h03 := hh 0 3 (by decide) (by decide)
  have h04 := hh 0 4 (by decide) (by decide)
  have h05 := hh 0 5 (by decide) (by decide)
  have h10 := hh 1 0 (by decide) (by decide)
  have h11 := hh 1 1 (by decide) (by decide)
  have h12 := hh 1 2 (by decide) (by decide)
  have h13 := hh 1 3 (by decide) (by decide)
  have h14 := hh 1 4 (by decide) (by decide)
  have h15 := hh 1 5 (by decide) (by decide)
  have h20 := hh 2 0 (by decide) (by decide)
  have h21 := hh 2 1 (by decide) (by decide)
  have h22 := hh 2 2 (by decide) (by decide)
  have h23 := hh 2 3 (by decide) (by decide)
  have h24 := hh 2 4 (by decide) (by decide)
  have h25 := hh 2 5 (by decide) (by decide)
  have h30 := hh 3 0 (by decide) (by decide)
  have h31 := hh 3 1 (by decide) (by decide)
  have h32 := hh 3 2 (by decide) (by decide)
  have h33 := hh 3 3 (by decide) (by decide)
  have h34 := hh 3 4 (by decide) (by decide)
  have h35 := hh 3 5 (by decide) (by decide)
  have h40 := hh 4 0 (by decide) (by decide)
  have h41 := hh 4 1 (by decide) (by decide)
  have h42 := hh 4 2 (by decide) (by decide)
  have h43 := hh 4 3 (by decide) (by decide)
  have h44 := hh 4 4 (by decide) (by decide)
  have h45 := hh 4 5 (by decide) (by decide)
  have h50 := hh 5 0 (by decide) (by decide)
  have h51 := hh 5 1 (by decide) (by decide)
  have h52 := hh 5 2 (by decide) (by decide)
  have h53 := hh 5 3 (by decide) (by decide)
  have h54 := hh 5 4 (by decide) (by decide)
  have h55 := hh 5 5 (by decide) (by decide)
  norm_num at h00 h01 h02 h03 h04 h05 h10 h11 h12 h13 h14 h15 h20 h21 h22 h23 h24 h25 h30 h31 h32 h33 h34 h35 h40 h41 h42 h43 h44 h45 h50 h51 h52 h53 h54 h55
  linarith
theorem upper (a : ℕ → ℕ → ℝ) (h : blocks (n:=7) a)
    (b : ∀ i j, i<7 → j<7 → -1≤a i j ∧ a i j≤1) : total 7 a ≤ 7 := by
  rw [diag a h]
  have h0 := b 0 0 (by decide) (by decide)
  have h1 := b 1 1 (by decide) (by decide)
  have h2 := b 2 2 (by decide) (by decide)
  have h3 := b 3 3 (by decide) (by decide)
  have h4 := b 4 4 (by decide) (by decide)
  have h5 := b 5 5 (by decide) (by decide)
  have h6 := b 6 6 (by decide) (by decide)
  linarith
def exampleGrid (_i j : ℕ) : ℝ := if j%2=0 then 1 else -1
theorem attained : blocks (n:=7) exampleGrid ∧
    (∀ i j, i<7 → j<7 → -1≤exampleGrid i j ∧ exampleGrid i j≤1) ∧ total 7 exampleGrid=7 := by
  refine ⟨?_,?_,?_⟩
  · intro i j _ _
    unfold exampleGrid
    split_ifs at * <;> norm_num at * <;> omega
  · intro i j _ _
    unfold exampleGrid
    split_ifs <;> norm_num
  · norm_num [total,exampleGrid,Finset.sum_range_succ]
#print axioms part_a
#print axioms part_b
#print axioms upper
#print axioms attained
end LeanMathProofs.Range0901_0950.N0930
