import Lean
set_option autoImplicit false
/-!
# Rank-2 Menger algebra
Source: https://arxiv.org/pdf/1305.6885
Superassociation is a single structural assumption for ternary superposition
of binary operations. Its diagonal contraction is associative.
-/
namespace LeanMathProofs.Range0051_0100.N0066
structure RankTwo (α : Type) where
  compose : α → α → α → α
  witness : α
  superassoc : ∀ f g h u v, compose (compose f g h) u v =
    compose f (compose g u v) (compose h u v)

def diagonal {α : Type} (M : RankTwo α) (f g : α) := M.compose f g g

theorem diagonal_assoc {α : Type} (M : RankTwo α) (f g h : α) :
    diagonal M (diagonal M f g) h = diagonal M f (diagonal M g h) :=
  M.superassoc f g g h h

def functionModel : RankTwo (Bool → Bool → Bool) where
  compose := fun f g h x y => f (g x y) (h x y)
  witness := fun x _ => x
  superassoc := by intro f g h u v; rfl

#print axioms diagonal_assoc
#print axioms functionModel
end LeanMathProofs.Range0051_0100.N0066
