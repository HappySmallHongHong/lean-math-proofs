import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
/- Source: https://carmamaths.org/brailey/Research_papers/Some%20Remarks%20Concerning%20D%20-%20Metric%20Spaces.pdf
Dhage D-metric axioms. Counterexample: diagonal extraction need not obey
ordinary triangle; no disputed topological claims are used.
-/
namespace LeanMathProofs.Range0201_0250.N0236
structure DM (α : Type) where
  d : α→α→α→ℝ
  nonneg : ∀ x y z,0≤d x y z
  sep : ∀ x y z,d x y z=0↔x=y∧y=z
  swap : ∀ x y z,d x y z=d y x z
  cycle : ∀ x y z,d x y z=d y z x
  tetra : ∀ x y z a,d x y z≤d x y a+d x a z+d a y z
def nD (x y z : Fin 3) : Nat :=
  if x=y∧y=z then 0
  else if (x=0∨y=0∨z=0) ∧ (x=2∨y=2∨z=2) ∧ (x=y∨y=z∨x=z) then 3
  else 1
theorem nSep : ∀ x y z : Fin 3,nD x y z=0↔x=y∧y=z := by decide
theorem nSwap : ∀ x y z : Fin 3,nD x y z=nD y x z := by decide
theorem nCycle : ∀ x y z : Fin 3,nD x y z=nD y z x := by decide
theorem nTetra : ∀ x y z a : Fin 3,nD x y z≤nD x y a+nD x a z+nD a y z := by decide
def witness : DM (Fin 3) where
  d x y z := nD x y z
  nonneg := by intro x y z; exact Nat.cast_nonneg _
  sep := by intro x y z; exact_mod_cast nSep x y z
  swap := by intro x y z; exact_mod_cast nSwap x y z
  cycle := by intro x y z; exact_mod_cast nCycle x y z
  tetra := by intro x y z a; exact_mod_cast nTetra x y z a
def diagonal {α} (M : DM α) (x y : α) := M.d x y y+M.d y x x
theorem diagonalNotMetric : diagonal witness 0 2 > diagonal witness 0 1 + diagonal witness 1 2 := by
  have h : nD 0 2 2+nD 2 0 0 > (nD 0 1 1+nD 1 0 0)+(nD 1 2 2+nD 2 1 1) := by decide
  change (nD 0 2 2:ℝ)+(nD 2 0 0:ℝ) > ((nD 0 1 1:ℝ)+(nD 1 0 0:ℝ))+((nD 1 2 2:ℝ)+(nD 2 1 1:ℝ))
  exact_mod_cast h
#print axioms witness
#print axioms diagonalNotMetric
end LeanMathProofs.Range0201_0250.N0236
