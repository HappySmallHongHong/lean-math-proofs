import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Grabisch and Labreuche, Bi-capacities I: definition, Möbius transform
and interaction, https://arxiv.org/abs/0711.2114 .
Disjoint positive/negative event pairs carry opposite monotonicities.
-/
namespace LeanMathProofs.Range0251_0300.N0271
open Set
open scoped Classical

structure Capacity (X : Type) where
  v : Set X → Set X → ℝ
  zero : v ∅ ∅ = 0
  positiveTop : v univ ∅ = 1
  negativeTop : v ∅ univ = -1
  monoPos : ∀ a b c : Set X, Disjoint a c → Disjoint b c → a ⊆ b → v a c ≤ v b c
  monoNeg : ∀ a b c : Set X, Disjoint a b → Disjoint a c → b ⊆ c → v a c ≤ v a b

variable {X : Type} (V : Capacity X)
theorem sandwich (a b : Set X) (h : Disjoint a b) :
    V.v ∅ b ≤ V.v a b ∧ V.v a b ≤ V.v a ∅ := by
  exact ⟨V.monoPos ∅ a b (by simp) h (empty_subset _),
    V.monoNeg a ∅ b (by simp) h (empty_subset _)⟩

theorem bounds (a b : Set X) (h : Disjoint a b) : -1 ≤ V.v a b ∧ V.v a b ≤ 1 := by
  have hl := V.monoNeg ∅ b univ (by simp) (by simp) (subset_univ _)
  have hr := V.monoPos a univ ∅ (by simp) (by simp) (subset_univ _)
  rw [V.negativeTop] at hl
  rw [V.positiveTop] at hr
  exact ⟨hl.trans (sandwich V a b h).1,(sandwich V a b h).2.trans hr⟩

noncomputable def model : Capacity Bool where
  v := fun a b => (if true ∈ a then 1 else 0) - (if true ∈ b then 1 else 0)
  zero := by simp
  positiveTop := by simp
  negativeTop := by simp
  monoPos := by
    classical
    intro a b c hac hbc h
    by_cases ha : true ∈ a <;> by_cases hb : true ∈ b <;> simp_all
    exact False.elim (hb (h ha))
  monoNeg := by
    classical
    intro a b c hab hac h
    by_cases hb : true ∈ b <;> by_cases hc : true ∈ c <;> simp_all
    exact False.elim (hc (h hb))

#print axioms sandwich
#print axioms bounds
#print axioms model
end LeanMathProofs.Range0251_0300.N0271
