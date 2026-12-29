import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/- Source: https://www.m-hikari.com/imf-password2007/57-60-2007/parkIMF57-60-2007-1.pdf#page=3
Gau–Buehrer vague sets: truth and false evidence lower bounds with sum ≤ 1.
Prove interval nonemptiness and closure under evidence complement and union,
and pointwise De Morgan laws.
-/
namespace LeanMathProofs.Range0151_0200.N0200
structure VS (α : Type) where
  t : α → ℝ
  f : α → ℝ
  tNonneg : ∀ x, 0 ≤ t x
  fNonneg : ∀ x, 0 ≤ f x
  total : ∀ x, t x+f x≤1
theorem intervalNonempty {α} (A : VS α) (x : α) : ∃ r : ℝ, A.t x≤r ∧ r≤1-A.f x := by
  exact ⟨A.t x,le_rfl,by linarith [A.total x]⟩
def complement {α} (A : VS α) : VS α where
  t := A.f
  f := A.t
  tNonneg := A.fNonneg
  fNonneg := A.tNonneg
  total := by intro x; linarith [A.total x]
noncomputable def union {α} (A B : VS α) : VS α where
  t x := max (A.t x) (B.t x)
  f x := min (A.f x) (B.f x)
  tNonneg := by intro x; exact le_trans (A.tNonneg x) (le_max_left _ _)
  fNonneg := by intro x; exact le_min (A.fNonneg x) (B.fNonneg x)
  total := by intro x; rcases le_total (A.t x) (B.t x) with h|h
              · rw [max_eq_right h]; linarith [B.total x,min_le_right (A.f x) (B.f x)]
              · rw [max_eq_left h]; linarith [A.total x,min_le_left (A.f x) (B.f x)]
noncomputable def inter {α} (A B : VS α) : VS α := complement (union (complement A) (complement B))
theorem complementInvolutive {α} (A : VS α) : complement (complement A) = A := by cases A; rfl
theorem deMorgan {α} (A B : VS α) : complement (union A B) = inter (complement A) (complement B) := by
  unfold inter
  simp only [complementInvolutive]
noncomputable def witness : VS Bool where
  t _ := 1/3
  f _ := 1/4
  tNonneg := by intro; norm_num
  fNonneg := by intro; norm_num
  total := by intro; norm_num
#print axioms intervalNonempty
#print axioms union
#print axioms complementInvolutive
#print axioms deMorgan
#print axioms witness
end LeanMathProofs.Range0151_0200.N0200
