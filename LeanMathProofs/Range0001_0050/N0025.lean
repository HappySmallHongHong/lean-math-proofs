import Lean
set_option autoImplicit false
/-!
# BI-algebras
Source: https://reference-global.com/article/10.1515/auom-2017-0014?tab=preview
The two source identities imply right-zero neutrality and that every
right translation x ↦ x*(y*x) is the identity on its first argument.
-/
namespace LeanMathProofs.Range0001_0050.N0025
structure BI (α : Type) where
  op : α → α → α
  zero : α
  self_zero : ∀ x, op x x = zero
  absorption : ∀ x y, op x (op y x) = x

theorem right_zero {α : Type} (A : BI α) (x : α) : A.op x A.zero = x := by
  have h := A.absorption x x
  rw [A.self_zero] at h
  exact h

theorem zero_of_left_absorption {α : Type} (A : BI α) (x y : α)
    (h : A.op y x = y) : A.op x y = x ∧ A.op (A.op x y) x = A.zero := by
  have h' := A.absorption x y
  rw [h] at h'
  exact ⟨h', by rw [h', A.self_zero]⟩

def boolModel : BI Bool where
  op := fun x y => x && !y
  zero := false
  self_zero := by intro x; cases x <;> rfl
  absorption := by intro x y; cases x <;> cases y <;> rfl

#print axioms right_zero
#print axioms zero_of_left_absorption
#print axioms boolModel
end LeanMathProofs.Range0001_0050.N0025
