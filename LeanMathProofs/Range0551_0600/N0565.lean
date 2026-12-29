import Mathlib.Tactic.FinCases
/-! Involutory biquandles (bikei), Young & Nelson, Definition 3.1 and Example 3.4.
https://hanyang.scholarworks.kr/api/assets/0e4300f8-255e-4791-aff0-a04102c69337/download#page=4
The switch at a crossing is involutive; finite non-kei example.
-/
namespace LeanMathProofs.Range0551_0600.N0565
structure BikeiA (X : Type*) where
  below : X → X → X
  above : X → X → X
  diag : ∀ x, below x x = above x x
  invBelow : ∀ x y, below (below x y) y = x
  invAbove : ∀ x y, above (above x y) y = x
  absorbBelow : ∀ x y, below x (above y x) = below x y
  absorbAbove : ∀ x y, above x (below y x) = above x y
  exchangeBB : ∀ x y z, below (below x y) (below z y) = below (below x z) (above y z)
  exchangeBA : ∀ x y z, above (below x y) (below z y) = below (above x z) (above y z)
  exchangeAA : ∀ x y z, above (above x y) (above z y) = above (above x z) (above y z)

def crossing (B : BikeiA X) (p : X × X) :=
  (B.below p.1 p.2, B.above p.2 p.1)

theorem crossingInvolutive (B : BikeiA X) (x y : X) :
    crossing B (crossing B (x,y)) = (x,y) := by
  change (B.below (B.below x y) (B.above y x),
    B.above (B.above y x) (B.below x y)) = _
  apply Prod.ext
  · change B.below (B.below x y) (B.above y x) = x
    rw [← B.absorbAbove y x, B.absorbBelow, B.invBelow]
  · change B.above (B.above y x) (B.below x y) = y
    rw [← B.absorbBelow x y, B.absorbAbove, B.invAbove]

def model : BikeiA Bool where
  below := fun x _ => !x
  above := fun x _ => !x
  diag := by decide
  invBelow := by decide
  invAbove := by decide
  absorbBelow := by decide
  absorbAbove := by decide
  exchangeBB := by decide
  exchangeBA := by decide
  exchangeAA := by decide

theorem notKei : model.above false false ≠ false := by decide
#print axioms crossingInvolutive
#print axioms model
#print axioms notKei
end LeanMathProofs.Range0551_0600.N0565
