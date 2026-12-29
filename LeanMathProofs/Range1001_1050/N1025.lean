import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Meilă, Comparing Clusterings – An Axiomatic View, A1–A3,
https://www.cs.columbia.edu/~verma/classes/uml/ref/clustering_comparing_axiomatic_view_meila.pdf
p4. Lattice alignment component (not the variable-domain convex additivity A4).
General bounded join semilattice, orientation coarsest=⊥. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1025

structure Alignment (P : Type*) [SemilatticeSup P] [BoundedOrder P] where
  d : P → P → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  endpoints : ∀ x, d ⊥ x + d x ⊤ = d ⊥ ⊤
  joinAdd : ∀ x y, d x y = d x (x ⊔ y) + d y (x ⊔ y)

theorem orderDifference {P : Type*} [SemilatticeSup P] [BoundedOrder P]
    (D : Alignment P) {x y : P} (_h : x ≤ y)
    (chain : D.d ⊥ x + D.d x y = D.d ⊥ y) :
    D.d x y = D.d x ⊤ - D.d y ⊤ := by
  linarith [D.endpoints x, D.endpoints y]

theorem upperBound {P : Type*} [SemilatticeSup P] [BoundedOrder P]
    (D : Alignment P) (x : P) : D.d ⊥ x ≤ D.d ⊥ ⊤ := by
  linarith [D.endpoints x, D.nonneg x ⊤]

theorem globalBound {P : Type*} [SemilatticeSup P] [BoundedOrder P]
    (D : Alignment P) (x y : P) : D.d x y ≤ 2 * D.d ⊥ ⊤ := by
  have h := D.tri x ⊤ y
  rw [D.symm ⊤ y] at h
  linarith [D.endpoints x,D.endpoints y,D.nonneg ⊥ x,D.nonneg ⊥ y]

def boolModel : Alignment Bool where
  d x y := if x = y then 0 else 1
  nonneg x y := by split <;> norm_num
  diag x := by simp
  symm x y := by cases x <;> cases y <;> rfl
  tri x y z := by cases x <;> cases y <;> cases z <;> norm_num
  endpoints x := by cases x <;> norm_num
  joinAdd x y := by cases x <;> cases y <;> norm_num

theorem modelSeparated : boolModel.d false true = 1 := rfl
#print axioms orderDifference
#print axioms upperBound
#print axioms globalBound
#print axioms boolModel
#print axioms modelSeparated
end LeanMathProofs.Range1001_1050.N1025
