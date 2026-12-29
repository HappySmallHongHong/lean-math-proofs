import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
/-!
# Sedghi–Shobe–Aliouche S metric
Source: https://euclid.matf.bg.ac.rs/index.php/vesnik/article/download/mv12309/pdf/633 (2012, Definition 1.2)
A symmetric distance on pairs is not initially assumed; the S metric is
ternary. Derive symmetry on the diagonal-pair restriction, separation,
and the relaxed triangle with factor 2.
-/
namespace LeanMathProofs.Range0051_0100.N0070
structure SMetric (α : Type) where
  witness : α
  S : α → α → α → ℝ
  nonnegative : ∀ x y z, 0 ≤ S x y z
  zero_iff : ∀ x y z, S x y z = 0 ↔ x = y ∧ y = z
  ternary_triangle : ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a

noncomputable def diagonal {α : Type} (D : SMetric α) (x y : α) : ℝ := D.S x x y

theorem diagonal_symm {α : Type} (D : SMetric α) (x y : α) :
    diagonal D x y = diagonal D y x := by
  unfold diagonal
  have hx := (D.zero_iff x x x).2 ⟨rfl,rfl⟩
  have hy := (D.zero_iff y y y).2 ⟨rfl,rfl⟩
  have h1 := D.ternary_triangle x x y x
  have h2 := D.ternary_triangle y y x y
  linarith

theorem diagonal_zero {α : Type} (D : SMetric α) (x y : α) :
    diagonal D x y = 0 ↔ x = y := by
  unfold diagonal
  rw [D.zero_iff]
  simp

theorem relaxed_triangle {α : Type} (D : SMetric α) (x y z : α) :
    diagonal D x z ≤ 2*(diagonal D x y + diagonal D y z) := by
  have ht := D.ternary_triangle x x z y
  have hs := diagonal_symm D z y
  have hn := D.nonnegative y y z
  unfold diagonal at *
  linarith

noncomputable def boolS (x y z : Bool) : ℝ := if x = y ∧ y = z then 0 else 1

noncomputable def model : SMetric Bool where
  witness := false
  S := boolS
  nonnegative := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [boolS]
  zero_iff := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [boolS]
  ternary_triangle := by
    intro x y z a
    cases x <;> cases y <;> cases z <;> cases a <;> norm_num [boolS]

#print axioms diagonal_symm
#print axioms diagonal_zero
#print axioms relaxed_triangle
#print axioms model
end LeanMathProofs.Range0051_0100.N0070
