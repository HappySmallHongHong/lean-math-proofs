import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://link.springer.com/article/10.1186/1687-1812-2012-204
Metric-like spaces (Amini-Harandi): derive a bound on self-distance and give
a metric-like space violating the stronger partial-metric condition d(x,x) ≤ d(x,y).
-/
namespace LeanMathProofs.Range0101_0150.N0125
structure ML (α : Type) where
  d : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  sep : ∀ x y, d x y = 0 → x=y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
theorem selfBound {α} (D : ML α) (x y : α) : D.d x x ≤ 2*D.d x y := by
  have h := D.tri x y x
  rw [D.symm y x] at h
  linarith
def d (x y : Bool) : ℝ := if x=y then 2 else 1
def witness : ML Bool where
  d := d
  nonneg := by intro x y; cases x <;> cases y <;> norm_num [d]
  sep := by intro x y h; cases x <;> cases y <;> norm_num [d] at h ⊢
  symm := by intro x y; cases x <;> cases y <;> norm_num [d]
  tri := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [d]
theorem failsPartial : witness.d true true > witness.d true false := by norm_num [witness,d]
#print axioms selfBound
#print axioms witness
#print axioms failsPartial
end LeanMathProofs.Range0101_0150.N0125
