import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://carmamaths.org/brailey/Research_papers/A%20new%20Approach%20to%20Generalized%20Metric%20Spaces.pdf
Mustafa-Sims G-metric; induced ordinary metric pair formula.
-/
namespace LeanMathProofs.Range0101_0150.N0117
structure GM (α : Type) where
  g : α → α → α → ℝ
  nonneg : ∀ x y z, 0 ≤ g x y z
  zero : ∀ x, g x x x = 0
  pos : ∀ x y, x ≠ y → 0 < g x x y
  small : ∀ x y z, y ≠ z → g x x y ≤ g x y z
  swap : ∀ x y z, g x y z = g y x z
  cycle : ∀ x y z, g x y z = g y z x
  rect : ∀ x y z a, g x y z ≤ g x a a + g a y z
def dist {α} (G : GM α) (x y : α) := G.g x y y + G.g y x x
theorem symm {α} (G : GM α) (x y : α) : dist G x y = dist G y x := by
  unfold dist; exact add_comm _ _
theorem triangle {α} (G : GM α) (x y z : α) :
    dist G x z ≤ dist G x y + dist G y z := by
  unfold dist
  linarith [G.rect x z z y,G.rect z x x y]
theorem separation {α} (G : GM α) (x y : α) : dist G x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hn
    have hp := G.pos x y hn
    have hs := G.cycle y x x
    unfold dist at h
    linarith [G.nonneg x y y]
  · intro h; subst y; simp [dist,G.zero]
def discrete (x y z : Bool) : ℝ := if x=y ∧ y=z then 0 else 1
def witness : GM Bool where
  g := discrete
  nonneg := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [discrete]
  zero := by intro x; cases x <;> norm_num [discrete]
  pos := by intro x y h; cases x <;> cases y <;> simp_all [discrete]
  small := by intro x y z h; cases x <;> cases y <;> cases z <;> simp_all [discrete]
  swap := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [discrete]
  cycle := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [discrete]
  rect := by intro x y z a; cases x <;> cases y <;> cases z <;> cases a <;> norm_num [discrete]
#print axioms dist
#print axioms symm
#print axioms triangle
#print axioms separation
#print axioms witness
end LeanMathProofs.Range0101_0150.N0117
