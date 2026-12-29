import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false
/-!
# Bryant–Tupper diversity (finite ground space)
Source: https://dmtcs.episciences.org/articles/2080/download#page=4
A nonnegative function on finite subsets is zero precisely for cardinality
at most one, with a three-set triangle inequality. On finite ground types
every predicate is a finite subset. Restriction to pairs gives a metric.
-/
namespace LeanMathProofs.Range0001_0050.N0047
def Union {α : Type} (A B : α → Prop) : α → Prop := fun x => A x ∨ B x
def Singleton {α : Type} (x : α) : α → Prop := fun y => y = x
def Small {α : Type} (A : α → Prop) : Prop := ∀ x y, A x → A y → x = y

structure Diversity (α : Type) where
  ground : List α
  exhaustive : ∀ x, x ∈ ground
  δ : (α → Prop) → ℝ
  nonnegative : ∀ A, 0 ≤ δ A
  zero_small : ∀ A, δ A = 0 ↔ Small A
  triangle : ∀ A B C, (∃ x, C x) →
    δ (Union A B) ≤ δ (Union A C) + δ (Union C B)

noncomputable def dist {α : Type} (D : Diversity α) (x y : α) : ℝ :=
  D.δ (Union (Singleton x) (Singleton y))

theorem dist_nonnegative {α : Type} (D : Diversity α) (x y : α) :
    0 ≤ dist D x y := D.nonnegative _

theorem dist_symm {α : Type} (D : Diversity α) (x y : α) : dist D x y = dist D y x := by
  unfold dist
  congr 1
  funext z
  apply propext
  exact or_comm

theorem dist_zero {α : Type} (D : Diversity α) (x y : α) : dist D x y = 0 ↔ x = y := by
  unfold dist
  rw [D.zero_small]
  constructor
  · intro h
    exact h x y (Or.inl rfl) (Or.inr rfl)
  · intro h
    subst y
    intro p q hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> exact hp.trans hq.symm

theorem dist_triangle {α : Type} (D : Diversity α) (x y z : α) :
    dist D x z ≤ dist D x y + dist D y z :=
  D.triangle (Singleton x) (Singleton z) (Singleton y) ⟨y,rfl⟩

noncomputable def boolδ (A : Bool → Prop) : ℝ := by
  classical
  exact if A false ∧ A true then 1 else 0

noncomputable def model : Diversity Bool where
  ground := [false,true]
  exhaustive := by intro x; cases x <;> simp
  δ := boolδ
  nonnegative := by
    classical
    intro A
    by_cases h : A false ∧ A true <;> norm_num [boolδ,h]
  zero_small := by
    classical
    intro A
    by_cases hf : A false <;> by_cases ht : A true
    · norm_num [boolδ,hf,ht]
      intro hs
      exact Bool.noConfusion (hs false true hf ht)
    · norm_num [boolδ,hf,ht]
      intro x y hx hy
      cases x <;> cases y <;> simp_all
    · norm_num [boolδ,hf,ht]
      intro x y hx hy
      cases x <;> cases y <;> simp_all
    · norm_num [boolδ,hf,ht]
      intro x y hx hy
      cases x <;> cases y <;> simp_all
  triangle := by
    classical
    intro A B C ⟨c,hc⟩
    by_cases a0 : A false <;> by_cases a1 : A true <;>
      by_cases b0 : B false <;> by_cases b1 : B true <;>
      by_cases c0 : C false <;> by_cases c1 : C true <;>
      cases c <;> norm_num [boolδ, Union, a0,a1,b0,b1,c0,c1] at *

#print axioms dist_nonnegative
#print axioms dist_symm
#print axioms dist_zero
#print axioms dist_triangle
#print axioms model
end LeanMathProofs.Range0001_0050.N0047
