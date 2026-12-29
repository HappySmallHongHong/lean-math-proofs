import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
/- Source: https://www.journals.rgnpublications.com/index.php/cma/article/download/2083/1601/8880
Branciari rectangular metric axioms. A four-point example exhibits failure
of the ordinary triangle even with nonvacuous rectangle condition. -/
namespace LeanMathProofs.Range0101_0150.N0130
structure RM (α : Type) where
  d : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  sep : ∀ x y, d x y = 0 ↔ x=y
  symm : ∀ x y, d x y = d y x
  rectangle : ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
    d x y ≤ d x u + d u v + d v y
def d (x y : Fin 4) : ℝ :=
  if x = y then 0 else if (x=0 ∧ y=2) ∨ (x=2 ∧ y=0) then 3 else 1
def witness : RM (Fin 4) where
  d := d
  nonneg := by intro x y; unfold d; split <;> (try split) <;> norm_num
  sep := by intro x y; unfold d; split <;> (try split) <;> simp_all
  symm := by intro x y; by_cases h : x = y
             · subst y; rfl
             · simp [d,h,Ne.symm h,or_comm,and_comm]
  rectangle := by
    intro x y u v h1 h2 h3 h4 h5
    have ha : x ≠ u := Ne.symm h1
    have hb : v ≠ y := h4
    simp only [d, if_neg ha, if_neg h5, if_neg hb]
    repeat
      first | split | norm_num
theorem failsOrdinary : witness.d 0 2 > witness.d 0 1 + witness.d 1 2 := by
  change d 0 2 > d 0 1 + d 1 2
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  norm_num [d,h02,h01,h12,h10,h20]
#print axioms witness
#print axioms failsOrdinary
end LeanMathProofs.Range0101_0150.N0130
