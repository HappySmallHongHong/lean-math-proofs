import Lean

/-!
# B-algebras
Source: https://emis.de/ft/21624 (Neggers and Kim).
B1--B3 are explicit hypotheses. Derive right translation invertibility, right
cancellation and the double-negation law. Integer subtraction is a model.
-/
namespace LeanMathProofs.Range0001_0050.N0023
structure B (α : Type) where
  op : α → α → α
  zero : α
  self : ∀ x, op x x = zero
  right_zero : ∀ x, op x zero = x
  law : ∀ x y z, op (op x y) z = op x (op z (op zero y))

variable {α : Type} (A : B α)
theorem undo_right (x y : α) : A.op (A.op x y) (A.op A.zero y) = x := by
  rw [A.law, A.self, A.right_zero]

theorem right_cancel (x y z : α) (h : A.op x z = A.op y z) : x = y := by
  calc
    x = A.op (A.op x z) (A.op A.zero z) := (undo_right A x z).symm
    _ = A.op (A.op y z) (A.op A.zero z) := by rw [h]
    _ = y := undo_right A y z

theorem double_negation (y : α) : A.op A.zero (A.op A.zero y) = y := by
  simpa only [A.self] using undo_right A y y

def integerModel : B Int where
  op x y := x - y
  zero := 0
  self := by intro x; omega
  right_zero := by intro x; omega
  law := by intro x y z; omega

#print axioms undo_right
#print axioms right_cancel
#print axioms double_negation
#print axioms integerModel
end LeanMathProofs.Range0001_0050.N0023
